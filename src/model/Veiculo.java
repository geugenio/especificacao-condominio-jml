package model;

import java.io.Serializable;

public class Veiculo implements Serializable {
    private /*@ spec_public nullable @*/ String placa, modelo, tipo;
    private /*@ spec_public nullable @*/ Residente residente;

    //@ public normal_behavior
    //@ ensures this.placa == null;
    //@ ensures this.modelo == null;
    //@ ensures this.tipo == null;
    //@ ensures this.residente == null;
    //@ pure
    public Veiculo() {
    }

    //@ public normal_behavior
    //@ ensures this.placa == placa;
    //@ ensures this.modelo == modelo;
    //@ ensures this.tipo == tipo;
    //@ ensures this.residente == residente;
    //@ pure
    public Veiculo(/*@ nullable @*/ String placa, /*@ nullable @*/ String modelo, /*@ nullable @*/ String tipo,
            /*@ nullable @*/ Residente residente) {
        this.placa = placa;
        this.modelo = modelo;
        this.tipo = tipo;
        this.residente = residente;
    }

    //@ public normal_behavior
    //@ ensures \result == placa;
    public /*@ spec_pure nullable @*/ String getPlaca() {
        return placa;
    }

    //@ public normal_behavior
    //@ assignable this.placa;
    //@ ensures this.placa == placa;
    public void setPlaca(/*@ nullable @*/ String placa) {
        this.placa = placa;
    }

    //@ public normal_behavior
    //@ ensures \result == modelo;
    public /*@ spec_pure nullable @*/ String getModelo() {
        return modelo;
    }

    //@ public normal_behavior
    //@ assignable this.modelo;
    //@ ensures this.modelo == modelo;
    public void setModelo(/*@ nullable @*/ String modelo) {
        this.modelo = modelo;
    }

    //@ public normal_behavior
    //@ ensures \result == tipo;
    public /*@ spec_pure nullable @*/ String getTipo() {
        return tipo;
    }

    //@ public normal_behavior
    //@ assignable this.tipo;
    //@ ensures this.tipo == tipo;
    public void setTipo(/*@ nullable @*/ String tipo) {
        this.tipo = tipo;
    }

    //@ public normal_behavior
    //@ ensures \result == residente;
    public /*@ spec_pure nullable @*/ Residente getResidente() {
        return residente;
    }

    //@ public normal_behavior
    //@ assignable this.residente;
    //@ ensures this.residente == residente;
    public void setResidente(/*@ nullable @*/ Residente residente) {
        this.residente = residente;
    }

    /*@ also
      @ public behavior
      @   ensures \result != null;
      @*/
    @Override
    public String toString() {
        return "Veiculo [placa=" + placa + ", modelo=" + modelo + ", tipo=" + tipo + ", residente=" + residente + "]";
    }

}
