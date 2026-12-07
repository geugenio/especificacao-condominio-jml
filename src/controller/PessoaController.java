// src/controller/PessoaController.java
package controller;

import model.Residente;
import model.Visitante;
import util.Log;
import util.Ser;

import java.time.LocalDate;
import java.util.ArrayList;
import java.util.List;

import controller.interfaces.IPessoa;

public class PessoaController implements IPessoa{
    private /*@ nullable @*/ List<Residente> residentes;
    //@ in listaDeResidentes;
    //@ private represents listaDeResidentes = residentes;

    private /*@ nullable @*/ List<Visitante> visitantes;
    //@ in listaDeVisitantes;
    //@ private represents listaDeVisitantes = visitantes;

    public PessoaController(List<Residente> residentes, List<Visitante> visitantes) {
        this.residentes = residentes;
        this.visitantes = visitantes;

        try {
            carregarDadosResidente();
            carregarDadosVisitante();
        } catch (Exception e) {
            System.err.println("ERRO AO CARREGAR DADOS DE PESSOAS");
        }
    }

    //Métodos Residentes
    public boolean cadastrarResidente(Residente residente) throws Exception {
        if (obterResidente(residente.getCpf()) != null) {
            String mensagem = "Residente já está cadastrado com este CPF.";
            System.out.println(mensagem);
            return false;
        }

        residentes.add(residente);
        //@ assert residentes.values.contains(residente);

        Log.gravar("Residente cadastrado de nome " + residente.getNome() + " e telefone: " + residente.getContato());
        salvarDadosResidente();

        return true;
    }

    public /*@ nullable @*/ Residente obterResidente(String cpf) {
        List<Residente> lista = residentes;
        final int tamanho = lista.size();
        /*@ loop_invariant 0 <= i && i <= tamanho;
          @ loop_invariant tamanho == lista.values.length;
          @ loop_invariant (\forall \bigint j; 0 <= j && j < i; !(lista.values[j].cpf.equals(cpf)));
          @ loop_writes i;
          @ decreases tamanho - i;
          @*/
        for (int i = 0; i < tamanho; i++) {
            Residente residente = lista.get(i);
            //@ assert residente == lista.values[i];
            String cpfAtual = residente.getCpf();
            //@ assert cpfAtual == lista.values[i].cpf;
            if (cpfAtual.equals(cpf)) {
                return residente;
            }
        }
        return null;
    }

    public /*@ nullable @*/ Residente obterResidentePorBlocoEApartamento(int bloco, int apartamento) {
        List<Residente> lista = residentes;
        final int tamanho = lista.size();
        /*@ loop_invariant 0 <= i && i <= tamanho;
          @ loop_invariant tamanho == lista.values.length;
          @ loop_invariant (\forall \bigint j; 0 <= j && j < i; !(lista.values[j].bloco == bloco && lista.values[j].apartamento == apartamento));
          @ loop_writes i;
          @ decreases tamanho - i;
          @*/
        for (int i = 0; i < tamanho; i++) {
            Residente residente = lista.get(i);
            //@ assert residente == lista.values[i];
            if (residente.getBloco() == bloco && residente.getApartamento() == apartamento) {
                return residente;
            }
        }
        return null;
    }

    public List<Residente> listarResidentes() {
        return new ArrayList<>(residentes);
    }

    public void atualizarResidente(Residente residente, String nome, String contato, int bloco, int apto, /*@ nullable @*/ LocalDate dtaNascimento) throws Exception {
        residente.setNome(nome);
        residente.setContato(contato);
        residente.setBloco(bloco);
        residente.setApartamento(apto);
        residente.setDataNascimento(dtaNascimento);
        //@ assert residente.nome == nome && residente.contato == contato;
        //@ assert residente.bloco == bloco && residente.apartamento == apto;
        //@ assert residente.dataNascimento == dtaNascimento;

        Log.gravar("Atualização para o residente de nome " + residente.getNome() + " e telefone: " + residente.getContato());
        salvarDadosResidente();
    }

    public void removerResidente(String cpf) throws Exception {
        String strNome = obterResidente(cpf).getNome();
        String strTelefone = obterResidente(cpf).getContato();
        residentes.removeIf(residente -> residente.getCpf().equals(cpf));

        Log.gravar("Exclusão para o residente de CPF " + strNome + " e telefone " + strTelefone);
        salvarDadosResidente();
    }

    //Métodos Visitantes
    public boolean cadastrarVisitante(Visitante visitante) throws Exception {
        if (obterVisitantePorNomeETelefone(visitante.getNome(), visitante.getContato()) != null) {
            System.out.println("Ja existe um visitante cadastrado com este nome e telefone!");
            return false;
        }

        visitantes.add(visitante);
        //@ assert visitantes.values.contains(visitante);

        Log.gravar("Visitante cadastrado de nome " + visitante.getNome() + " e telefone: " + visitante.getContato());
        salvarDadosVisitante();

        return true;
    }

    public /*@ nullable @*/ Visitante obterVisitante(int id) {
        List<Visitante> lista = visitantes;
        final int tamanho = lista.size();
        /*@ loop_invariant 0 <= i && i <= tamanho;
          @ loop_invariant tamanho == lista.values.length;
          @ loop_invariant (\forall \bigint j; 0 <= j && j < i; lista.values[j].id != id);
          @ loop_writes i;
          @ decreases tamanho - i;
          @*/
        for (int i = 0; i < tamanho; i++) {
            Visitante visitante = lista.get(i);
            //@ assert visitante == lista.values[i];
            if (visitante.getId() == id) {
                return visitante;
            }
        }
        return null;
    }

    public List<Visitante> listarVisitantes() {
        return new ArrayList<>(visitantes);
    }

    public void atualizarVisitante(Visitante visitante, String nome, String telefone) throws Exception {
        visitante.setNome(nome);
        visitante.setContato(telefone);
        //@ assert visitante.nome == nome && visitante.contato == telefone;

        
        Log.gravar("Atualização para o visitante de nome " + visitante.getNome() + " e telefone: " + visitante.getContato());
        salvarDadosVisitante();
    }

    public void removerVisitante(int id) throws Exception {
        String strNome = obterVisitante(id).getNome();
        String strTelefone = obterVisitante(id).getContato();
        visitantes.removeIf(visitante -> visitante.getId() == id);

        Log.gravar("Atualização para o visitante de nome " + strNome + " e telefone: " + strTelefone);
        salvarDadosVisitante();
    }

    public /*@ nullable @*/ Visitante obterVisitantePorNomeETelefone(String nome, String telefone) {
        List<Visitante> lista = visitantes;
        final int tamanho = lista.size();
        /*@ loop_invariant 0 <= i && i <= tamanho;
          @ loop_invariant tamanho == lista.values.length;
          @ loop_invariant (\forall \bigint j; 0 <= j && j < i; !(lista.values[j].nome.equalsIgnoreCase(nome) && lista.values[j].contato.equals(telefone)));
          @ loop_writes i;
          @ decreases tamanho - i;
          @*/
        for (int i = 0; i < tamanho; i++) {
            Visitante visitante = lista.get(i);
            //@ assert visitante == lista.values[i];
            if (visitante.getNome().equalsIgnoreCase(nome) && visitante.getContato().equals(telefone)) {
                return visitante;
            }
        }
        return null;
    }

    /*@ public normal_behavior
      @   requires listaDeVisitantes != null && listaDeVisitantes.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeVisitantes.values.length;
      @       listaDeVisitantes.values[i] != null && listaDeVisitantes.values[i].id >= 0);
      @   assignable \nothing;
      @   ensures \result != null ==> listaDeVisitantes.values.contains(\result)
      @       && \result.contato.equals(telefone);
      @   ensures \result == null ==> (\forall \bigint i; 0 <= i && i < listaDeVisitantes.values.length;
      @       !(listaDeVisitantes.values[i].contato.equals(telefone)));
      @*/
    public /*@ nullable @*/ Visitante obterVisitatePorTelefone(String telefone) {
        List<Visitante> lista = visitantes;
        final int tamanho = lista.size();
        /*@ loop_invariant 0 <= i && i <= tamanho;
          @ loop_invariant tamanho == lista.values.length;
          @ loop_invariant (\forall \bigint j; 0 <= j && j < i; !(lista.values[j].contato.equals(telefone)));
          @ loop_writes i;
          @ decreases tamanho - i;
          @*/
        for (int i = 0; i < tamanho; i++) {
            Visitante visitante = lista.get(i);
            //@ assert visitante == lista.values[i];
            if (visitante.getContato().equals(telefone)) {
                return visitante;
            }
        }
        return null;
    }

    public int gerarIdVisitante() {
        List<Visitante> lista = visitantes;
        final int tamanho = lista.size();
        if (tamanho <= 0) {
            return 1;
        }

        Visitante primeiro = lista.get(0);
        //@ assert primeiro == lista.values[0];
        int maiorId = primeiro.getId();
        /*@ loop_invariant 1 <= i && i <= tamanho;
          @ loop_invariant tamanho == lista.values.length;
          @ loop_invariant maiorId < Integer.MAX_VALUE;
          @ loop_invariant (\forall \bigint j; 0 <= j && j < i; lista.values[j].id <= maiorId);
          @ loop_invariant (\exists \bigint j; 0 <= j && j < i; lista.values[j].id == maiorId);
          @ loop_writes i, maiorId;
          @ decreases tamanho - i;
          @*/
        for (int i = 1; i < tamanho; i++) {
            Visitante atual = lista.get(i);
            //@ assert atual == lista.values[i];
            int id = atual.getId();
            if (id > maiorId) {
                maiorId = id;
            }
        }
        return maiorId + 1;
    }

    //@ public behavior
    //@   assignable java.io.FileWriter.estadoDosArquivos;
    //@   signals (Exception e) e.getClass() == Exception.class;
    public void salvarDadosResidente() throws Exception {
        Ser.salvarResidente(residentes);
    }

    //@ private behavior
    //@   signals (Exception e) e.getClass() == Exception.class;
    private void carregarDadosResidente() throws Exception {
        residentes = Ser.lerResidentes();
    }

    //@ public behavior
    //@   assignable java.io.FileWriter.estadoDosArquivos;
    //@   signals (Exception e) e.getClass() == Exception.class;
    public void salvarDadosVisitante() throws Exception {
        Ser.salvarVisitante(visitantes);
    }

    //@ private behavior
    //@   signals (Exception e) e.getClass() == Exception.class;
    private void carregarDadosVisitante() throws Exception {
        visitantes = Ser.lerVisitantes();
    }
}
