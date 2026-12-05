package io.rustedduck.jdbc;

import java.sql.*;
import java.math.*;
import java.nio.file.*;
import java.util.Arrays;

/** Standalone integration fixture. Run with the built JNI library. */
public final class JdbcSmoke {
    private static void check(boolean ok,String message){if(!ok)throw new AssertionError(message);}
    private static void expectSql(Throwing action)throws Exception{
        try{action.run();throw new AssertionError("expected SQLException");}catch(SQLException expected){}
    }
    @FunctionalInterface interface Throwing{void run()throws Exception;}
    public static void main(String[] args)throws Exception{
        try(Connection c=DriverManager.getConnection("jdbc:rustedduck::memory:");
            Statement s=c.createStatement()){
            check(c.getMetaData().supportsTransactions(),"metadata transactions");
            check(!c.getMetaData().supportsSavepoints(),"unsupported savepoints");
            s.executeUpdate("CREATE TABLE t(id BIGINT, amount DECIMAL(20,4), text VARCHAR)");
            c.setAutoCommit(false);
            try(PreparedStatement p=c.prepareStatement("INSERT INTO t VALUES (?,?,?)")){
                check(p.getParameterMetaData().getParameterCount()==3,"parameter count");
                expectSql(p::executeUpdate);
                p.setLong(1,1);
                p.setBigDecimal(2,new BigDecimal("1234567890123456.7890"));
                p.setString(3,"'; DELETE FROM t; --");
                p.addBatch();
                p.setLong(1,2);p.setBigDecimal(2,new BigDecimal("0.0000"));p.setNull(3,Types.VARCHAR);p.addBatch();
                check(Arrays.equals(p.executeBatch(),new int[]{1,1}),"batch row counts");
            }
            c.commit();c.setAutoCommit(true);
            try(ResultSet r=s.executeQuery("SELECT id,amount,text FROM t ORDER BY id")){
                check(r.getMetaData().getPrecision(2)==20,"decimal precision");
                check(r.getMetaData().getScale(2)==4,"decimal scale");
                check(r.next()&&r.getLong(1)==1,"first row");
                check(r.getBigDecimal(2).equals(new BigDecimal("1234567890123456.7890")),"exact decimal");
                check(r.getString(3).equals("'; DELETE FROM t; --"),"literal binding");
                check(r.next()&&r.getString(3)==null&&r.wasNull(),"null");
                check(!r.next(),"end");
            }
            try(ResultSet r=s.executeQuery("SELECT amount FROM t WHERE id=99")){
                check(r.getMetaData().getColumnType(1)==Types.DECIMAL,"empty type");
                check(!r.next(),"empty result");
            }
            c.setAutoCommit(false);s.executeUpdate("DELETE FROM t");c.rollback();c.setAutoCommit(true);
            try(ResultSet r=s.executeQuery("SELECT COUNT(*) FROM t")){check(r.next()&&r.getLong(1)==2,"rollback");}
            expectSql(()->c.createStatement(ResultSet.TYPE_SCROLL_INSENSITIVE,ResultSet.CONCUR_READ_ONLY));
        }
        // A persistent file requires the existing Unix durable backend.
        if(args.length>0){
            String url="jdbc:rustedduck:"+Path.of(args[0]).toAbsolutePath();
            try(Connection a=DriverManager.getConnection(url);Connection b=DriverManager.getConnection(url);
                Statement x=a.createStatement();Statement y=b.createStatement()){
                x.executeUpdate("CREATE TABLE t(x BIGINT)");
                a.setAutoCommit(false);x.executeUpdate("INSERT INTO t VALUES (7)");
                try(ResultSet r=y.executeQuery("SELECT COUNT(*) FROM t")){check(r.next()&&r.getLong(1)==0,"snapshot isolation");}
                a.commit();
                try(ResultSet r=y.executeQuery("SELECT x FROM t")){check(r.next()&&r.getLong(1)==7,"commit visibility");}
            }
        }
    }
}
