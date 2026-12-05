package model;

public class Visitante extends Pessoa {
    private /*@ spec_public @*/ int id;
    private /*@ spec_public nullable @*/ Residente residente;

    //@ public invariant id >= 0;

    //@ public normal_behavior
    //@ ensures this.nome == nome;
    //@ ensures this.contato == contato;
    //@ ensures this.id == 0;
    //@ ensures this.residente == null;
    //@ pure
    public Visitante(String nome, String contato) {
        super(nome, contato);
    }

    //@ public normal_behavior
    //@ requires id >= 0;
    //@ ensures this.nome == nome;
    //@ ensures this.contato == contato;
    //@ ensures this.id == id;
    //@ ensures this.residente == residente;
    //@ pure
    public Visitante(int id, String nome, String contato, /*@ nullable @*/ Residente residente) {
        super(nome, contato);
        this.id = id;
        this.residente = residente;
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
    public /*@ spec_pure nullable @*/ Residente getResidente() {
        return residente;
    }

    //@ public normal_behavior
    //@ assignable this.residente;
    //@ ensures this.residente == residente;
    public void setResidente(/*@ nullable @*/ Residente residente) {
        this.residente = residente;
    }

    //@ also
    //@ public behavior
    //@ assignable \nothing;
    //@ ensures \result != null;
    @Override
    public String toString() {
        return "Visitante [id=" + id + ", residente=" + residente + "]";
    }
}

