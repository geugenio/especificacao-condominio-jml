package model;

import java.io.Serializable;

public abstract class Pessoa implements Serializable {
    private /*@ spec_public @*/ String nome;
    private /*@ spec_public @*/ String contato;

    //@ public normal_behavior
    //@ ensures this.nome == nome;
    //@ ensures this.contato == contato;
    //@ pure
    public Pessoa(String nome, String contato) {
        this.nome = nome;
        this.contato = contato;
    }

    //@ public normal_behavior
    //@ ensures \result == nome;
    public /*@ spec_pure @*/ String getNome() {
        return nome;
    }

    //@ public normal_behavior
    //@ assignable this.nome;
    //@ ensures this.nome == nome;
    public void setNome(String nome) {
        this.nome = nome;
    }

    //@ public normal_behavior
    //@ ensures \result == contato;
    public /*@ spec_pure @*/ String getContato() {
        return contato;
    }

    //@ public normal_behavior
    //@ assignable this.contato;
    //@ ensures this.contato == contato;
    public void setContato(String contato) {
        this.contato = contato;
    }

}
