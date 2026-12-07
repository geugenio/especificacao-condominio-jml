package controller;

import java.time.LocalDateTime;
import java.util.ArrayList;
import java.util.List;

import controller.interfaces.IEntrega;
import model.Entrega;
import util.Log;
import util.Ser;

public class EntregaController implements IEntrega {

    private /*@ spec_public nullable @*/ List<Entrega> entregas;
    //@ in listaDeEntregas;
    //@ public represents listaDeEntregas = entregas;

    //@ public normal_behavior
    //@ assignable \everything;
    public EntregaController(List<Entrega> entregas) {
        this.entregas = entregas;
        try {
            carregarDados();
        } catch (Exception e) {
            System.err.println("ERRO AO CARREGAR DADOS DE ENTREGAS");
        }
    }

    //@ also
    //@ public behavior
    //@ requires entregas != null;
    //@ requires entregas.size() < Integer.MAX_VALUE;
    //@ ensures entregas != null;
    //@ ensures entregas.size() == \old(entregas.size()) + 1;
    //@ ensures entregas.get(entregas.size() - 1) == entrega;
    //@ signals_only Exception;
    @Override
    public void adicionarEntrega(Entrega entrega) throws Exception {
        this.entregas.add(entrega);

        Log.gravar("Entrega recebida para o residente " + entrega.getResidente().getNome());
        salvarDados();
    }

    //@ also
    //@ public normal_behavior
    //@ requires entregas != null;
    //@ requires (\forall int i; 0 <= i < entregas.size(); entregas.get(i) != null);
    //@ assignable \nothing;
    //@ ensures \fresh(\result);
    //@ ensures \result.size() <= entregas.size();
    //@ ensures (\forall int i; 0 <= i < \result.size(); \result.get(i) != null && (\exists int j; 0 <= j < entregas.size(); entregas.get(j) == \result.get(i)));
    @Override
    public List<Entrega> listarEntregasPorCpf(int cpf) {
        List<Entrega> resultado = new ArrayList<>();
        int tamanho = this.entregas.size();
        if (tamanho <= 0) {
            return resultado;
        }
        //@ maintaining 0 <= i && i <= tamanho;
        //@ maintaining resultado != this.entregas;
        //@ maintaining 0 <= resultado.size() && resultado.size() <= i;
        //@ maintaining (\forall int k; 0 <= k < resultado.size(); resultado.get(k) != null && (\exists int j; 0 <= j < i; this.entregas.get(j) == resultado.get(k)));
        //@ loop_writes i, resultado.*;
        //@ decreases tamanho - i;
        for (int i = 0; i < tamanho; i++) {
            Entrega entrega = this.entregas.get(i);
            if (entrega.getResidente().getClass().equals(cpf)) {
                int antes = resultado.size();
                resultado.add(entrega);
                //@ assert resultado.size() == antes + 1;
                //@ assert resultado.get(antes) == entrega;
            }
        }
        return resultado;
    }

    //@ also
    //@ public normal_behavior
    //@ requires entregas != null;
    //@ requires (\forall int i; 0 <= i < entregas.size(); entregas.get(i) != null);
    //@ ensures entregas == \old(entregas);
    //@ ensures entregas.size() == \old(entregas.size());
    //@ ensures (\exists int i; 0 <= i < \old(entregas.size()); \old(entregas.get(i).getId()) == id) ==> (\exists int i; 0 <= i < entregas.size(); entregas.get(i).getId() == id && entregas.get(i).isRetirada() && entregas.get(i).getDataRecebimento() == dataRetirada);
    @Override
    public void registrarRetirada(int id, LocalDateTime dataRetirada) {
        int indice = -1;
        int tamanho = entregas.size();
        if (tamanho <= 0) {
            return;
        }
        //@ maintaining 0 <= i && i <= tamanho;
        //@ maintaining indice == -1;
        //@ maintaining (\forall int k; 0 <= k < i; entregas.get(k).getId() != id);
        //@ loop_writes i, indice;
        //@ decreases tamanho - i;
        for (int i = 0; i < tamanho; i++) {
            if (entregas.get(i).getId() == id) {
                indice = i;
                break;
            }
        }
        if (indice != -1) {
            Entrega entrega = entregas.get(indice);
            entrega.setRetirada(true);
            entrega.setDataRecebimento(dataRetirada);
            //@ assert 0 <= indice && indice < entregas.size();
            //@ assert entregas.get(indice) == entrega;
            //@ assert entregas.get(indice).getId() == id;
            //@ assert entregas.get(indice).isRetirada();
            //@ assert entregas.get(indice).getDataRecebimento() == dataRetirada;
        }
    }

    //@ also
    //@ public normal_behavior
    //@ requires entregas != null;
    //@ requires (\forall int i; 0 <= i < entregas.size(); entregas.get(i) != null);
    //@ assignable \nothing;
    //@ ensures \fresh(\result);
    //@ ensures \result.size() <= entregas.size();
    //@ ensures (\forall int i; 0 <= i < \result.size(); \result.get(i) != null && !\result.get(i).isRetirada() && (\exists int j; 0 <= j < entregas.size(); entregas.get(j) == \result.get(i)));
    @Override
    public List<Entrega> listarTodasEntregasNaoRetiradas() {
        List<Entrega> resultado = new ArrayList<>();
        int tamanho = this.entregas.size();
        if (tamanho <= 0) {
            return resultado;
        }
        //@ maintaining 0 <= i && i <= tamanho;
        //@ maintaining resultado != this.entregas;
        //@ maintaining 0 <= resultado.size() && resultado.size() <= i;
        //@ maintaining (\forall int k; 0 <= k < resultado.size(); resultado.get(k) != null && !resultado.get(k).isRetirada() && (\exists int j; 0 <= j < i; this.entregas.get(j) == resultado.get(k)));
        //@ loop_writes i, resultado.*;
        //@ decreases tamanho - i;
        for (int i = 0; i < tamanho; i++) {
            Entrega entrega = this.entregas.get(i);
            if (!entrega.isRetirada()) {
                int antes = resultado.size();
                resultado.add(entrega);
                //@ assert resultado.size() == antes + 1;
                //@ assert resultado.get(antes) == entrega;
            }
        }
        return resultado;
    }

    //@ also
    //@ public normal_behavior
    //@ requires entregas != null;
    //@ requires (\forall int i; 0 <= i < entregas.size(); entregas.get(i) != null);
    //@ assignable \nothing;
    //@ ensures \fresh(\result);
    //@ ensures \result.size() <= entregas.size();
    //@ ensures (\forall int i; 0 <= i < \result.size(); \result.get(i) != null && !\result.get(i).isRetirada() && (\exists int j; 0 <= j < entregas.size(); entregas.get(j) == \result.get(i)));
    @Override
    public List<Entrega> listarEntregasNaoRetiradasPorResidente(String cpf) {
        List<Entrega> resultado = new ArrayList<>();
        int tamanho = this.entregas.size();
        if (tamanho <= 0) {
            return resultado;
        }
        //@ maintaining 0 <= i && i <= tamanho;
        //@ maintaining resultado != this.entregas;
        //@ maintaining 0 <= resultado.size() && resultado.size() <= i;
        //@ maintaining (\forall int k; 0 <= k < resultado.size(); resultado.get(k) != null && !resultado.get(k).isRetirada() && (\exists int j; 0 <= j < i; this.entregas.get(j) == resultado.get(k)));
        //@ loop_writes i, resultado.*;
        //@ decreases tamanho - i;
        for (int i = 0; i < tamanho; i++) {
            Entrega entrega = this.entregas.get(i);
            /*@ nullable @*/ String cpfResidente = entrega.getResidente().getCpf();
            if (!entrega.isRetirada() && cpfResidente != null && cpfResidente.equals(cpf)) {
                int antes = resultado.size();
                resultado.add(entrega);
                //@ assert resultado.size() == antes + 1;
                //@ assert resultado.get(antes) == entrega;
            }
        }
        return resultado;
    }

    //@ also
    //@ public normal_behavior
    //@ requires entregas != null;
    //@ requires (\forall int i; 0 <= i < entregas.size(); entregas.get(i) != null);
    //@ assignable \nothing;
    //@ ensures \fresh(\result);
    //@ ensures \result.size() <= entregas.size();
    //@ ensures (\forall int i; 0 <= i < \result.size(); \result.get(i) != null && \result.get(i).isRetirada() && (\exists int j; 0 <= j < entregas.size(); entregas.get(j) == \result.get(i)));
    @Override
    public List<Entrega> listarEntregasRealizadas() {
        List<Entrega> resultado = new ArrayList<>();
        int tamanho = this.entregas.size();
        if (tamanho <= 0) {
            return resultado;
        }
        //@ maintaining 0 <= i && i <= tamanho;
        //@ maintaining resultado != this.entregas;
        //@ maintaining 0 <= resultado.size() && resultado.size() <= i;
        //@ maintaining (\forall int k; 0 <= k < resultado.size(); resultado.get(k) != null && resultado.get(k).isRetirada() && (\exists int j; 0 <= j < i; this.entregas.get(j) == resultado.get(k)));
        //@ loop_writes i, resultado.*;
        //@ decreases tamanho - i;
        for (int i = 0; i < tamanho; i++) {
            Entrega entrega = this.entregas.get(i);
            if (entrega.isRetirada()) {
                int antes = resultado.size();
                resultado.add(entrega);
                //@ assert resultado.size() == antes + 1;
                //@ assert resultado.get(antes) == entrega;
            }
        }
        return resultado;
    }

    //@ also
    //@ public normal_behavior
    //@ requires entregas != null;
    //@ requires (\forall int i; 0 <= i < entregas.size(); entregas.get(i) != null && entregas.get(i).getId() < Integer.MAX_VALUE);
    //@ assignable \nothing;
    //@ ensures \result >= 1;
    //@ ensures entregas.isEmpty() ==> \result == 1;
    //@ ensures !entregas.isEmpty() ==> (\exists int i; 0 <= i < entregas.size(); \result == entregas.get(i).getId() + 1 && (\forall int j; 0 <= j < entregas.size(); entregas.get(j).getId() <= entregas.get(i).getId()));
    @Override
    public int gerarIdEntrega() {
        int tamanho = entregas.size();
        if (tamanho <= 0) {
            return 1;
        }
        int maiorId = entregas.get(0).getId();
        //@ maintaining 1 <= i && i <= tamanho;
        //@ maintaining tamanho == entregas.size();
        //@ maintaining 0 <= maiorId && maiorId < Integer.MAX_VALUE;
        //@ maintaining (\forall int j; 0 <= j < i; entregas.get(j).getId() <= maiorId);
        //@ maintaining (\exists int j; 0 <= j < i; entregas.get(j).getId() == maiorId);
        //@ loop_writes i, maiorId;
        //@ decreases tamanho - i;
        for (int i = 1; i < tamanho; i++) {
            Entrega atual = entregas.get(i);
            //@ assert atual != null && atual.getId() < Integer.MAX_VALUE;
            int idAtual = atual.getId();
            if (idAtual > maiorId) {
                maiorId = idAtual;
            }
        }
        return maiorId + 1;
    }

    //@ public behavior
    //@ signals_only Exception;
    public void salvarDados() throws Exception {
        Ser.salvarEntrega(entregas);
    }

    //@ private behavior
    //@ signals_only Exception;
    private void carregarDados() throws Exception {
        entregas = Ser.lerEntregas();
    }
}
