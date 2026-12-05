package model;

import java.io.Serializable;
import java.time.LocalDateTime;

public class Entrega implements Serializable {
    private /*@ spec_public @*/ int id;
    private /*@ spec_public @*/ Residente residente;
    private /*@ spec_public @*/ String descricao;
    private /*@ spec_public @*/ LocalDateTime dataRecebimento;
    private /*@ spec_public @*/ boolean retirada;

    //@ public invariant id >= 0;
    //@ public initially !retirada;

    //@ public normal_behavior
    //@ requires id >= 0;
    //@ ensures this.id == id;
    //@ ensures this.residente == residente;
    //@ ensures this.descricao == descricao;
    //@ ensures this.dataRecebimento == dataRecebimento;
    //@ ensures !this.retirada;
    //@ pure
    public Entrega(int id, Residente residente, String descricao, LocalDateTime dataRecebimento) {
        this.id = id;
        this.residente = residente;
        this.descricao = descricao;
        this.dataRecebimento = dataRecebimento;
        this.retirada = false;
    }

    //@ public normal_behavior
    //@ ensures \result == id;
    public /*@ spec_pure @*/ int getId() {
        return id;
    }

    //@ public normal_behavior
    //@ requires id >= 0;
    //@ assignable this.id;
    //@ ensures this.id == id;
    public void setId(int id) {
        this.id = id;
    }

    //@ public normal_behavior
    //@ ensures \result == residente;
    public /*@ spec_pure @*/ Residente getResidente() {
        return residente;
    }

    //@ public normal_behavior
    //@ assignable this.residente;
    //@ ensures this.residente == residente;
    public void setResidente(Residente residente) {
        this.residente = residente;
    }

    //@ public normal_behavior
    //@ ensures \result == descricao;
    public /*@ spec_pure @*/ String getDescricao() {
        return descricao;
    }

    //@ public normal_behavior
    //@ assignable this.descricao;
    //@ ensures this.descricao == descricao;
    public void setDescricao(String descricao) {
        this.descricao = descricao;
    }

    //@ public normal_behavior
    //@ ensures \result == dataRecebimento;
    public /*@ spec_pure @*/ LocalDateTime getDataRecebimento() {
        return dataRecebimento;
    }

    //@ public normal_behavior
    //@ assignable this.dataRecebimento;
    //@ ensures this.dataRecebimento == dataRecebimento;
    public void setDataRecebimento(LocalDateTime dataRecebimento) {
        this.dataRecebimento = dataRecebimento;
    }

    //@ public normal_behavior
    //@ ensures \result == retirada;
    public /*@ spec_pure @*/ boolean isRetirada() {
        return retirada;
    }

    //@ public normal_behavior
    //@ assignable this.retirada;
    //@ ensures this.retirada == retirada;
    public void setRetirada(boolean retirada) {
        this.retirada = retirada;
    }

    /*@ also
      @ public behavior
      @   ensures \result != null;
      @*/
    @Override
    public String toString() {
        return "Entrega [id=" + id + ", residente=" + residente + ", descricao=" + descricao + ", dataRecebimento="
                + dataRecebimento + ", retirada=" + retirada + "]";
    }
}

