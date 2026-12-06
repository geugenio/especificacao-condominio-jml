package model;

import java.io.Serializable;
import java.time.LocalDate;
import java.util.concurrent.Callable;

public class Reserva implements Serializable{
    // Mantém a leitura das reservas gravadas antes da inclusão deste método.
    private static final long serialVersionUID = -893212125901304724L;

    private /*@ spec_public @*/ int id;
    private /*@ spec_public @*/ Residente residente;
    private /*@ spec_public @*/ String area;
    private /*@ spec_public @*/ LocalDate dataReserva;

    //@ public invariant residente != null && area != null && dataReserva != null;

    // Construtor
    //@ requires residente != null && area != null && dataReserva != null;
    //@ ensures this.id == id && this.residente == residente;
    //@ ensures this.area == area && this.dataReserva == dataReserva;
    public Reserva(int id, Residente residente, String area, LocalDate dataReserva) {
        this.id = id;
        this.residente = residente;
        this.area = area;
        this.dataReserva = dataReserva;
    }


    // Getters e Setters
    //@ ensures \result == id;
    public /*@ pure @*/ int getId() {
        return id;
    }

    //@ ensures \result == residente;
    public /*@ spec_pure @*/ Residente getResidente() {
        return residente;
    }

    //@ requires residente != null;
    //@ assignable this.residente;
    //@ ensures this.residente == residente;
    public void setResidente(Residente residente) {
        this.residente = residente;
    }

    //@ public normal_behavior
    //@ ensures \result == area;
    public /*@ spec_pure @*/ String getArea() {
        return area;
    }

    //@ requires area != null;
    //@ assignable this.area;
    //@ ensures this.area == area;
    public void setArea(String area) {
        this.area = area;
    }

    //@ public normal_behavior
    //@ ensures \result == dataReserva;
    public /*@ spec_pure @*/ LocalDate getDataReserva() {
        return dataReserva;
    }

    //@ requires dataReserva != null;
    //@ assignable this.dataReserva;
    //@ ensures this.dataReserva == dataReserva;
    public void setDataReserva(LocalDate dataReserva) {
        this.dataReserva = dataReserva;
    }

    /*@ public behavior
      @   requires operacao != null;
      @   ensures residente != null && area != null && dataReserva != null;
      @   signals (Exception e) residente != null && area != null && dataReserva != null;
      @*/
    public final void preservarDadosObrigatorios(Callable<?> operacao) throws Exception {
        Residente residenteAnterior = residente;
        String areaAnterior = area;
        LocalDate dataAnterior = dataReserva;
        try {
            operacao.call();
        } finally {
            if (residente == null) {
                residente = residenteAnterior;
            }
            if (area == null) {
                area = areaAnterior;
            }
            if (dataReserva == null) {
                dataReserva = dataAnterior;
            }
        }
    }

    /*@ also public behavior
      @   ensures \result.startsWith("Reserva [id=");
      @   ensures \result.endsWith("]");
      @*/
    @Override
    public String toString() {
        return "Reserva [id=" + id + ", residente=" + residente + ", area=" + area + ", dataReserva=" + dataReserva
                + "]";
    }

    
}
