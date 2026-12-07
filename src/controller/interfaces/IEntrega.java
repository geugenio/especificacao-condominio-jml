package controller.interfaces;

import java.time.LocalDateTime;
import java.util.List;

import model.Entrega;

public interface IEntrega {
    //@ public model instance nullable List<Entrega> listaDeEntregas;

    //@ public behavior
    //@ requires listaDeEntregas != null;
    //@ requires listaDeEntregas.size() < Integer.MAX_VALUE;
    //@ ensures listaDeEntregas != null;
    //@ ensures listaDeEntregas.size() == \old(listaDeEntregas.size()) + 1;
    //@ ensures listaDeEntregas.get(listaDeEntregas.size() - 1) == entrega;
    //@ signals_only Exception;
    public abstract void adicionarEntrega(Entrega entrega) throws Exception;

    //@ public normal_behavior
    //@ requires listaDeEntregas != null;
    //@ requires (\forall int i; 0 <= i < listaDeEntregas.size(); listaDeEntregas.get(i) != null);
    //@ assignable \nothing;
    //@ ensures \result != null;
    //@ ensures \fresh(\result);
    //@ ensures \result.size() <= listaDeEntregas.size();
    //@ ensures (\forall int i; 0 <= i < \result.size(); \result.get(i) != null && (\exists int j; 0 <= j < listaDeEntregas.size(); listaDeEntregas.get(j) == \result.get(i)));
    public abstract List<Entrega> listarEntregasPorCpf(int cpf);

    //@ public normal_behavior
    //@ requires listaDeEntregas != null;
    //@ requires (\forall int i; 0 <= i < listaDeEntregas.size(); listaDeEntregas.get(i) != null);
    //@ ensures listaDeEntregas == \old(listaDeEntregas);
    //@ ensures listaDeEntregas.size() == \old(listaDeEntregas.size());
    //@ ensures (\exists int i; 0 <= i < \old(listaDeEntregas.size()); \old(listaDeEntregas.get(i).getId()) == id) ==> (\exists int i; 0 <= i < listaDeEntregas.size(); listaDeEntregas.get(i).getId() == id && listaDeEntregas.get(i).isRetirada() && listaDeEntregas.get(i).getDataRecebimento() == dataRetirada);
    public abstract void registrarRetirada(int id, LocalDateTime dataRetirada);

    //@ public normal_behavior
    //@ requires listaDeEntregas != null;
    //@ requires (\forall int i; 0 <= i < listaDeEntregas.size(); listaDeEntregas.get(i) != null);
    //@ assignable \nothing;
    //@ ensures \result != null;
    //@ ensures \fresh(\result);
    //@ ensures \result.size() <= listaDeEntregas.size();
    //@ ensures (\forall int i; 0 <= i < \result.size(); \result.get(i) != null && !\result.get(i).isRetirada() && (\exists int j; 0 <= j < listaDeEntregas.size(); listaDeEntregas.get(j) == \result.get(i)));
    public abstract List<Entrega> listarTodasEntregasNaoRetiradas();

    //@ public normal_behavior
    //@ requires listaDeEntregas != null;
    //@ requires (\forall int i; 0 <= i < listaDeEntregas.size(); listaDeEntregas.get(i) != null);
    //@ assignable \nothing;
    //@ ensures \result != null;
    //@ ensures \fresh(\result);
    //@ ensures \result.size() <= listaDeEntregas.size();
    //@ ensures (\forall int i; 0 <= i < \result.size(); \result.get(i) != null && !\result.get(i).isRetirada() && (\exists int j; 0 <= j < listaDeEntregas.size(); listaDeEntregas.get(j) == \result.get(i)));
    public abstract List<Entrega> listarEntregasNaoRetiradasPorResidente(String cpf);

    //@ public normal_behavior
    //@ requires listaDeEntregas != null;
    //@ requires (\forall int i; 0 <= i < listaDeEntregas.size(); listaDeEntregas.get(i) != null);
    //@ assignable \nothing;
    //@ ensures \result != null;
    //@ ensures \fresh(\result);
    //@ ensures \result.size() <= listaDeEntregas.size();
    //@ ensures (\forall int i; 0 <= i < \result.size(); \result.get(i) != null && \result.get(i).isRetirada() && (\exists int j; 0 <= j < listaDeEntregas.size(); listaDeEntregas.get(j) == \result.get(i)));
    public abstract List<Entrega> listarEntregasRealizadas();

    //@ public normal_behavior
    //@ requires listaDeEntregas != null;
    //@ requires (\forall int i; 0 <= i < listaDeEntregas.size(); listaDeEntregas.get(i) != null && listaDeEntregas.get(i).getId() < Integer.MAX_VALUE);
    //@ assignable \nothing;
    //@ ensures \result >= 1;
    //@ ensures listaDeEntregas.isEmpty() ==> \result == 1;
    //@ ensures !listaDeEntregas.isEmpty() ==> (\exists int i; 0 <= i < listaDeEntregas.size(); \result == listaDeEntregas.get(i).getId() + 1 && (\forall int j; 0 <= j < listaDeEntregas.size(); listaDeEntregas.get(j).getId() <= listaDeEntregas.get(i).getId()));
    public abstract int gerarIdEntrega();

}
