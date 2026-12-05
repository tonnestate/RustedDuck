package io.rustedduck.jdbc;

import java.nio.*;
import java.nio.charset.StandardCharsets;
import java.sql.SQLException;

final class Native {
    static { System.loadLibrary("rustedduck_jdbc"); }
    private Native() {}
    static native byte[] invoke(int op,long h,long a,long b,byte[] input) throws SQLException;
    static final byte[] EMPTY=new byte[0];
    static byte[] call(int op,long h,long a,long b,byte[] data)throws SQLException {
        return invoke(op,h,a,b,data);
    }
    static byte[] call(int op,long h)throws SQLException{return call(op,h,0,0,EMPTY);}
    static byte[] utf8(String s){return s.getBytes(StandardCharsets.UTF_8);}
    static String text(byte[] b){return new String(b,StandardCharsets.UTF_8);}
    static ByteBuffer read(byte[] b){return ByteBuffer.wrap(b).order(ByteOrder.LITTLE_ENDIAN);}
    static long handle(int op,long h,byte[] input)throws SQLException{return read(call(op,h,0,0,input)).getLong();}
}
