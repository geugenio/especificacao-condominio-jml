package model;

import java.time.LocalDate;
import java.util.List;

public class Residente extends Pessoa {
    private /*@ spec_public @*/ int bloco, apartamento;
    private /*@ spec_public nullable @*/ LocalDate dataNascimento;
    private /*@ spec_public nullable @*/ String cpf;
    private /*@ spec_public nullable @*/ List<Veiculo> veiculos;

    //@ public invariant bloco >= 0 && apartamento >= 0;

    
    //@ ensures bloco == 0 && apartamento == 0;
    //@ ensures cpf == null && dataNascimento == null && veiculos == null;
    public Residente(String nome, String contato) {
        super(nome, contato);
    }

    //@ requires bloco > 0 && apartamento > 0;
    //@ ensures this.bloco == bloco && this.apartamento == apartamento;
    //@ ensures this.cpf == cpf && this.dataNascimento == dataNascimento && this.veiculos == veiculos;
    public Residente(String nome, String contato, String cpf, int bloco, int apartamento, LocalDate dataNascimento,
            /*@ nullable @*/ List<Veiculo> veiculos) {
        super(nome, contato);
        this.cpf = cpf;
        this.bloco = bloco;
        this.apartamento = apartamento;
        this.dataNascimento = dataNascimento;
        this.veiculos = veiculos;
    }

    //@ public normal_behavior
    //@ ensures \result == cpf;
    public /*@ spec_pure nullable @*/ String getCpf() {
        return cpf;
    }
    //@ assignable this.cpf;
    //@ ensures this.cpf == cpf;
    public void setCpf(/*@ nullable @*/ String cpf) {
        this.cpf = cpf;
    }
    //@ public normal_behavior
    //@ ensures \result == bloco;
    public /*@ pure @*/ int getBloco() {
        return bloco;
    }
    //@ requires bloco > 0;
    //@ assignable this.bloco;
    //@ ensures this.bloco == bloco;
    public void setBloco(int bloco) {
        this.bloco = bloco;
    }
    //@ public normal_behavior
    //@ ensures \result == apartamento;
    public /*@ pure @*/ int getApartamento() {
        return apartamento;
    }
    //@ requires apartamento > 0;
    //@ assignable this.apartamento;
    //@ ensures this.apartamento == apartamento;
    public void setApartamento(int apartamento) {
        this.apartamento = apartamento;
    }

    //@ ensures \result == dataNascimento;
    public /*@ spec_pure nullable @*/ LocalDate getDataNascimento() {
        return dataNascimento;
    }
    //@ assignable this.dataNascimento;
    //@ ensures this.dataNascimento == dataNascimento;
    public void setDataNascimento(/*@ nullable @*/ LocalDate dataNascimento) {
        this.dataNascimento = dataNascimento;
    }
    //@ ensures \result == veiculos;
    public /*@ spec_pure nullable @*/ List<Veiculo> getVeiculos() {
        return veiculos;
    }
    //@ assignable this.veiculos;
    //@ ensures this.veiculos == veiculos;
    public void setVeiculos(/*@ nullable @*/ List<Veiculo> veiculos) {
        this.veiculos = veiculos;
    }

    /*@ also public behavior
      @   ensures \result.startsWith("Residente [bloco=");
      @   ensures \result.endsWith("]");
      @*/
    @Override
    public String toString() {
        return "Residente [bloco=" + bloco + ", apartamento=" + apartamento + ", dataNascimento=" + dataNascimento
                + ", cpf=" + cpf + ", veiculos=" + veiculos + "]";
    }
    
    
}

