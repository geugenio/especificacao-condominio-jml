package model;

import java.io.Serializable;
import java.time.LocalDateTime;

public class Acesso implements Serializable {
    private /*@ spec_public @*/ int id;
    private /*@ spec_public nullable @*/ Residente residente;
    private /*@ spec_public nullable @*/ Visitante visitante;
    private /*@ spec_public nullable @*/ Veiculo veiculo;
    private /*@ spec_public @*/ LocalDateTime entrada;

    //@ public invariant id >= 0;
    //@ public initially residente == null;
    //@ public initially visitante == null;
    //@ public initially veiculo == null;

    //@ public normal_behavior
    //@ requires id >= 0;
    //@ ensures this.id == id;
    //@ ensures this.residente == null;
    //@ ensures this.visitante == null;
    //@ ensures this.veiculo == null;
    //@ ensures this.entrada == entrada;
    //@ pure
    public Acesso(int id, LocalDateTime entrada) {
        this.id = id;
        this.residente = null;
        this.visitante = null;
        this.veiculo = null;
        this.entrada = entrada;
    }

    //@ public normal_behavior
    //@ ensures \result == id;
    public /*@ spec_pure helper @*/ int getId() {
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
    public /*@ spec_pure nullable @*/ Residente getResidente() {
        return residente;
    }

    //@ public normal_behavior
    //@ assignable this.residente;
    //@ ensures this.residente == residente;
    public void setResidente(/*@ nullable @*/ Residente residente) {
        this.residente = residente;
    }

    //@ public normal_behavior
    //@ ensures \result == visitante;
    public /*@ spec_pure nullable @*/ Visitante getVisitante() {
        return visitante;
    }

    //@ public normal_behavior
    //@ assignable this.visitante;
    //@ ensures this.visitante == visitante;
    public void setVisitante(/*@ nullable @*/ Visitante visitante) {
        this.visitante = visitante;
    }

    //@ public normal_behavior
    //@ ensures \result == veiculo;
    public /*@ spec_pure nullable @*/ Veiculo getVeiculo() {
        return veiculo;
    }

    //@ public normal_behavior
    //@ assignable this.veiculo;
    //@ ensures this.veiculo == veiculo;
    public void setVeiculo(/*@ nullable @*/ Veiculo veiculo) {
        this.veiculo = veiculo;
    }

    //@ public normal_behavior
    //@ ensures \result == entrada;
    public /*@ pure helper @*/ LocalDateTime getEntrada() {
        return entrada;
    }

    //@ public normal_behavior
    //@ assignable this.entrada;
    //@ ensures this.entrada == entrada;
    public void setEntrada(LocalDateTime entrada) {
        this.entrada = entrada;
    }

    //@ also
    //@ public behavior
    //@ assignable \nothing;
    //@ ensures \result != null;
    @Override
    public String toString() {
        return "Acesso [id=" + id + ", residente=" + residente + ", visitante=" + visitante + ", veiculo=" + veiculo
                + ", entrada=" + entrada + "]";
    }

}
