package controller.interfaces;

import java.time.LocalDateTime;
import java.util.List;

import model.Entrega;

public interface IEntrega {
    //@ public model instance nullable List<Entrega> listaDeEntregas;

    //@ public behavior
    //@ requires listaDeEntregas != null;
    //@ requires listaDeEntregas.size() >= 0;
    //@ requires listaDeEntregas.size() < Integer.MAX_VALUE;
    //@ assignable listaDeEntregas.objectState, java.io.FileWriter.estadoDosArquivos;
    //@ ensures listaDeEntregas.size() == \old(listaDeEntregas.size()) + 1;
    //@ ensures listaDeEntregas.get(\old(listaDeEntregas.size())) == entrega;
    //@ signals_only Exception;
    public abstract void adicionarEntrega(Entrega entrega) throws Exception;

    //@ public normal_behavior
    //@ requires listaDeEntregas != null;
    //@ requires listaDeEntregas.size() >= 0;
    //@ requires (\forall int i; 0 <= i < listaDeEntregas.size(); listaDeEntregas.get(i) != null);
    //@ assignable \nothing;
    //@ ensures \fresh(\result);
    //@ ensures \result.size() <= listaDeEntregas.size();
    public abstract List<Entrega> listarEntregasPorCpf(int cpf);

    //@ public normal_behavior
    //@ requires listaDeEntregas != null;
    //@ requires listaDeEntregas.size() >= 0;
    //@ requires (\forall int i; 0 <= i < listaDeEntregas.size(); listaDeEntregas.get(i) != null);
    //@ ensures listaDeEntregas == \old(listaDeEntregas);
    //@ ensures listaDeEntregas.size() == \old(listaDeEntregas.size());
    public abstract void registrarRetirada(int id, LocalDateTime dataRetirada);

    //@ public normal_behavior
    //@ requires listaDeEntregas != null;
    //@ requires listaDeEntregas.size() >= 0;
    //@ requires (\forall int i; 0 <= i < listaDeEntregas.size(); listaDeEntregas.get(i) != null);
    //@ assignable \nothing;
    //@ ensures \fresh(\result);
    //@ ensures \result.size() <= listaDeEntregas.size();
    //@ ensures (\forall int k; 0 <= k < \result.size(); \result.get(k) != null && !\result.get(k).isRetirada());
    public abstract List<Entrega> listarTodasEntregasNaoRetiradas();

    //@ public normal_behavior
    //@ requires listaDeEntregas != null;
    //@ requires listaDeEntregas.size() >= 0;
    //@ requires (\forall int i; 0 <= i < listaDeEntregas.size(); listaDeEntregas.get(i) != null);
    //@ assignable \nothing;
    //@ ensures \fresh(\result);
    //@ ensures \result.size() <= listaDeEntregas.size();
    //@ ensures (\forall int k; 0 <= k < \result.size(); \result.get(k) != null && !\result.get(k).isRetirada() && \result.get(k).getResidente().getCpf() != null && \result.get(k).getResidente().getCpf().equals(cpf));
    public abstract List<Entrega> listarEntregasNaoRetiradasPorResidente(String cpf);

    //@ public normal_behavior
    //@ requires listaDeEntregas != null;
    //@ requires listaDeEntregas.size() >= 0;
    //@ requires (\forall int i; 0 <= i < listaDeEntregas.size(); listaDeEntregas.get(i) != null);
    //@ assignable \nothing;
    //@ ensures \fresh(\result);
    //@ ensures \result.size() <= listaDeEntregas.size();
    //@ ensures (\forall int k; 0 <= k < \result.size(); \result.get(k) != null && \result.get(k).isRetirada());
    public abstract List<Entrega> listarEntregasRealizadas();

    //@ public normal_behavior
    //@ requires listaDeEntregas != null;
    //@ requires listaDeEntregas.size() >= 0;
    //@ assignable \nothing;
    //@ ensures \result >= 1;
    //@ ensures listaDeEntregas.isEmpty() ==> \result == 1;
    //@ ensures (\forall int k; 0 <= k < listaDeEntregas.size(); listaDeEntregas.get(k) != null && listaDeEntregas.get(k).getId() < Integer.MAX_VALUE ==> \result > listaDeEntregas.get(k).getId());
    public abstract int gerarIdEntrega();

}
