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
    //@ assignable java.io.FileWriter.estadoDosArquivos, System.err.outputText;
    public EntregaController(List<Entrega> entregas) {
        this.entregas = entregas;
        try {
            carregarDados();
        } catch (Exception e) {
            System.err.println("ERRO AO CARREGAR DADOS DE ENTREGAS");
        }
    }

    @Override
    public void adicionarEntrega(Entrega entrega) throws Exception {
        this.entregas.add(entrega);

        Log.gravar("Entrega recebida para o residente " + entrega.getResidente().getNome());
        salvarDados();
    }

    @Override
    public List<Entrega> listarEntregasPorCpf(int cpf) {
        List<Entrega> resultado = new ArrayList<>();
        int tamanho = this.entregas.size();
        //@ maintaining 0 <= i && i <= tamanho;
        //@ maintaining resultado != this.entregas;
        //@ maintaining 0 <= resultado.size() && resultado.size() <= i;
        //@ loop_writes i, resultado.*;
        //@ decreases tamanho - i;
        for (int i = 0; i < tamanho; i++) {
            Entrega entrega = this.entregas.get(i);
            if (entrega.getResidente().getClass().equals(cpf)) {
                resultado.add(entrega);
            }
        }
        return resultado;
    }

    @Override
    public void registrarRetirada(int id, LocalDateTime dataRetirada) {
        int indice = -1;
        int tamanho = entregas.size();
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
        }
    }

    @Override
    public List<Entrega> listarTodasEntregasNaoRetiradas() {
        List<Entrega> resultado = new ArrayList<>();
        int tamanho = this.entregas.size();
        //@ maintaining 0 <= i && i <= tamanho;
        //@ maintaining resultado != this.entregas;
        //@ maintaining 0 <= resultado.size() && resultado.size() <= i;
        //@ maintaining (\forall int k; 0 <= k < resultado.size(); resultado.get(k) != null && !resultado.get(k).isRetirada());
        //@ loop_writes i, resultado.*;
        //@ decreases tamanho - i;
        for (int i = 0; i < tamanho; i++) {
            Entrega entrega = this.entregas.get(i);
            if (!entrega.isRetirada()) {
                resultado.add(entrega);
            }
        }
        return resultado;
    }

    @Override
    public List<Entrega> listarEntregasNaoRetiradasPorResidente(String cpf) {
        List<Entrega> resultado = new ArrayList<>();
        int tamanho = this.entregas.size();
        //@ maintaining 0 <= i && i <= tamanho;
        //@ maintaining resultado != this.entregas;
        //@ maintaining 0 <= resultado.size() && resultado.size() <= i;
        //@ maintaining (\forall int k; 0 <= k < resultado.size(); resultado.get(k) != null && !resultado.get(k).isRetirada() && resultado.get(k).getResidente().getCpf() != null && resultado.get(k).getResidente().getCpf().equals(cpf));
        //@ loop_writes i, resultado.*;
        //@ decreases tamanho - i;
        for (int i = 0; i < tamanho; i++) {
            Entrega entrega = this.entregas.get(i);
            /*@ nullable @*/ String cpfResidente = entrega.getResidente().getCpf();
            if (!entrega.isRetirada() && cpfResidente != null && cpfResidente.equals(cpf)) {
                resultado.add(entrega);
            }
        }
        return resultado;
    }

    @Override
    public List<Entrega> listarEntregasRealizadas() {
        List<Entrega> resultado = new ArrayList<>();
        int tamanho = this.entregas.size();
        //@ maintaining 0 <= i && i <= tamanho;
        //@ maintaining resultado != this.entregas;
        //@ maintaining 0 <= resultado.size() && resultado.size() <= i;
        //@ maintaining (\forall int k; 0 <= k < resultado.size(); resultado.get(k) != null && resultado.get(k).isRetirada());
        //@ loop_writes i, resultado.*;
        //@ decreases tamanho - i;
        for (int i = 0; i < tamanho; i++) {
            Entrega entrega = this.entregas.get(i);
            if (entrega.isRetirada()) {
                resultado.add(entrega);
            }
        }
        return resultado;
    }

    @Override
    public int gerarIdEntrega() {
        int maxId = 0;
        int tamanho = entregas.size();
        //@ maintaining 0 <= i && i <= tamanho;
        //@ maintaining 0 <= maxId && maxId < Integer.MAX_VALUE;
        //@ maintaining tamanho == 0 ==> maxId == 0;
        //@ maintaining (\forall int k; 0 <= k < i; entregas.get(k) != null && entregas.get(k).getId() < Integer.MAX_VALUE ==> entregas.get(k).getId() <= maxId);
        //@ loop_writes i, maxId;
        //@ decreases tamanho - i;
        for (int i = 0; i < tamanho; i++) {
            Entrega atual = entregas.get(i);
            if (atual != null && atual.getId() > maxId && atual.getId() < Integer.MAX_VALUE) {
                maxId = atual.getId();
            }
        }
        return maxId + 1;
    }

    //@ public behavior
    //@ assignable java.io.FileWriter.estadoDosArquivos;
    //@ signals_only Exception;
    //@ signals (Exception e) e.getClass() == Exception.class;
    public void salvarDados() throws Exception {
        Ser.salvarEntrega(entregas);
    }

    //@ private behavior
    //@ assignable entregas, java.io.FileWriter.estadoDosArquivos;
    //@ signals_only Exception;
    //@ signals (Exception e) e.getClass() == Exception.class;
    private void carregarDados() throws Exception {
        entregas = Ser.lerEntregas();
    }
}
