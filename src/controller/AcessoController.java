package controller;

import java.time.LocalDateTime;
import java.time.LocalDate;
import java.util.ArrayList;
import java.util.List;
import java.util.stream.Collectors;

import controller.interfaces.IAcesso;
import model.Acesso;
import model.Residente;
import model.Veiculo;
import model.Visitante;
import util.Log;
import util.Ser;

public class AcessoController implements IAcesso {
    private /*@ spec_public nullable @*/ List<Acesso> acessos;
    //@ in listaDeAcessos;
    //@ private represents listaDeAcessos = acessos;

    /*@ public normal_behavior
      @   requires acessos != null && acessos.size() >= 0;
      @   assignable java.io.FileWriter.estadoDosArquivos;
      @*/
    public AcessoController(List<Acesso> acessos) {
        this.acessos = acessos;
        try {
            carregarDados();
        } catch (Exception e) {
            System.err.println("ERRO AO CARREGAR DADOS DE ACESSOS");
        }
    }

    /*@ also public behavior
      @   requires acessos != null && acessos.size() >= 0 && residente != null && entrada != null;
      @   requires (\forall \bigint i; 0 <= i && i < acessos.values.length;
      @       acessos.values[i] != null && acessos.values[i].id < Integer.MAX_VALUE);
      @   assignable acessos.values, java.io.FileWriter.estadoDosArquivos;
      @   ensures acessos.values.length == \old(acessos.values.length) + 1;
      @   ensures (\forall \bigint i; 0 <= i && i < \old(acessos.values.length);
      @       acessos.values[i] == \old(acessos.values[i]));
      @   ensures acessos.values[\old(acessos.values.length)] != null;
      @   ensures acessos.values[\old(acessos.values.length)].residente == residente;
      @   ensures acessos.values[\old(acessos.values.length)].visitante == null;
      @   ensures acessos.values[\old(acessos.values.length)].veiculo == null;
      @   ensures acessos.values[\old(acessos.values.length)].entrada == entrada;
      @   ensures (\forall \bigint i; 0 <= i && i < \old(acessos.values.length);
      @       \old(acessos.values[i].id) < acessos.values[\old(acessos.values.length)].id);
      @   signals (Exception e) acessos.values.length == \old(acessos.values.length) + 1;
      @*/
    public void registrarEntradaResidente(Residente residente, LocalDateTime entrada) throws Exception {
        Acesso acesso = new Acesso(gerarIdAcesso(), entrada);
        acesso.setResidente(residente);
        acessos.add(acesso);

        Log.gravar("Entrada registrada para o residente " + residente.getNome());
        salvarDados();
    }

    /*@ also public behavior
      @   requires acessos != null && acessos.size() >= 0 && visitante != null && entrada != null;
      @   requires (\forall \bigint i; 0 <= i && i < acessos.values.length;
      @       acessos.values[i] != null && acessos.values[i].id < Integer.MAX_VALUE);
      @   assignable acessos.values, java.io.FileWriter.estadoDosArquivos;
      @   ensures acessos.values.length == \old(acessos.values.length) + 1;
      @   ensures (\forall \bigint i; 0 <= i && i < \old(acessos.values.length);
      @       acessos.values[i] == \old(acessos.values[i]));
      @   ensures acessos.values[\old(acessos.values.length)] != null;
      @   ensures acessos.values[\old(acessos.values.length)].visitante == visitante;
      @   ensures acessos.values[\old(acessos.values.length)].residente == null;
      @   ensures acessos.values[\old(acessos.values.length)].veiculo == null;
      @   ensures acessos.values[\old(acessos.values.length)].entrada == entrada;
      @   ensures (\forall \bigint i; 0 <= i && i < \old(acessos.values.length);
      @       \old(acessos.values[i].id) < acessos.values[\old(acessos.values.length)].id);
      @   signals (Exception e) acessos.values.length == \old(acessos.values.length) + 1;
      @*/
    public void registrarEntradaVisitante(Visitante visitante, LocalDateTime entrada) throws Exception {

        Acesso acesso = new Acesso(gerarIdAcesso(), entrada);
        acesso.setVisitante(visitante);
        acessos.add(acesso);

        Log.gravar("Entrada registrada para o visitante " + visitante.getNome());
        salvarDados();
    }

    /*@ also public behavior
      @   requires acessos != null && acessos.size() >= 0 && veiculo != null && entrada != null;
      @   requires (\forall \bigint i; 0 <= i && i < acessos.values.length;
      @       acessos.values[i] != null && acessos.values[i].id < Integer.MAX_VALUE);
      @   assignable acessos.values, java.io.FileWriter.estadoDosArquivos;
      @   ensures acessos.values.length == \old(acessos.values.length) + 1;
      @   ensures (\forall \bigint i; 0 <= i && i < \old(acessos.values.length);
      @       acessos.values[i] == \old(acessos.values[i]));
      @   ensures acessos.values[\old(acessos.values.length)] != null;
      @   ensures acessos.values[\old(acessos.values.length)].veiculo == veiculo;
      @   ensures acessos.values[\old(acessos.values.length)].residente == null;
      @   ensures acessos.values[\old(acessos.values.length)].visitante == null;
      @   ensures acessos.values[\old(acessos.values.length)].entrada == entrada;
      @   ensures (\forall \bigint i; 0 <= i && i < \old(acessos.values.length);
      @       \old(acessos.values[i].id) < acessos.values[\old(acessos.values.length)].id);
      @   signals (Exception e) acessos.values.length == \old(acessos.values.length) + 1;
      @*/
    public void registrarEntradaVeiculo(Veiculo veiculo, LocalDateTime entrada) throws Exception {

        Acesso acesso = new Acesso(gerarIdAcesso(), entrada);
        acesso.setVeiculo(veiculo);
        acessos.add(acesso);

        Log.gravar("Entrada registrada do veiculo " + veiculo.getModelo() + " placa: " + veiculo.getPlaca());
        salvarDados();
    }
    
    /*@ also public normal_behavior
      @   requires acessos != null && acessos.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < acessos.values.length; acessos.values[i] != null);
      @   assignable \nothing;
      @   ensures \result != null && \result != acessos;
      @   ensures \result.values.length == acessos.values.length;
      @   ensures (\forall \bigint i; 0 <= i && i < acessos.values.length;
      @       \result.values[i] == acessos.values[i]);
      @*/
    public List<Acesso> listarAcessos() {
        return new ArrayList<>(acessos);
    }

    
    /*@ also public normal_behavior
      @   requires acessos != null && acessos.size() >= 0 && dia != null;
      @   requires (\forall \bigint i; 0 <= i && i < acessos.values.length;
      @       acessos.values[i] != null && acessos.values[i].entrada != null);
      @   assignable \nothing;
      @   ensures \result != null;
      @   ensures \result.values.length <= acessos.values.length;
      @   ensures (\forall \bigint i; 0 <= i && i < \result.values.length;
      @       \result.values[i] != null && acessos.values.contains(\result.values[i]));
      @*/
    public List<Acesso> listarAcessosDia(LocalDate dia) {
        return acessos.stream()
            .filter(acesso -> acesso.getEntrada().toLocalDate().isEqual(dia))
            .collect(Collectors.toList());
    }

    /*@ also public normal_behavior
      @   requires acessos != null && acessos.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < acessos.values.length;
      @       acessos.values[i] != null && acessos.values[i].id < Integer.MAX_VALUE);
      @   assignable \nothing;
      @   ensures \result >= 1;
      @   ensures \old(acessos.isEmpty()) ==> \result == 1;
      @   ensures (\forall \bigint i; 0 <= i && i < \old(acessos.values.length);
      @       \old(acessos.values[i].id) < \result);
      @   ensures !\old(acessos.isEmpty()) ==> (\exists \bigint i; 0 <= i && i < \old(acessos.values.length);
      @       \result == \old(acessos.values[i].id) + 1);
      @*/
    public int gerarIdAcesso() {
        List<Acesso> lista = acessos;
        final int tamanho = lista.size();
        if (tamanho == 0) {
            return 1;
        }

        Acesso primeiro = lista.get(0);
        //@ assert primeiro == lista.values[0];
        int maiorId = primeiro.getId();
        /*@ loop_invariant 1 <= i && i <= tamanho;
          @ loop_invariant tamanho == lista.values.length;
          @ loop_invariant 0 <= maiorId && maiorId < Integer.MAX_VALUE;
          @ loop_invariant (\forall \bigint j; 0 <= j && j < i; lista.values[j].id <= maiorId);
          @ loop_invariant (\exists \bigint j; 0 <= j && j < i; lista.values[j].id == maiorId);
          @ loop_writes i, maiorId;
          @ decreases tamanho - i;
          @*/
        for (int i = 1; i < tamanho; i++) {
            Acesso atual = lista.get(i);
            //@ assert atual == lista.values[i];
            int id = atual.getId();
            if (id > maiorId) {
                maiorId = id;
            }
        }
        return maiorId + 1;
    }
    
    /*@ public behavior
      @   assignable java.io.FileWriter.estadoDosArquivos;
      @   signals (Exception e) e.getClass() == Exception.class;
      @*/
    public void salvarDados() throws Exception {
        Ser.salvarAcesso(acessos);
    }

    /*@ private behavior
      @   assignable this.acessos, java.io.FileWriter.estadoDosArquivos;
      @   signals (Exception e) this.acessos == \old(this.acessos);
      @*/
    private void carregarDados() throws Exception {
        acessos = Ser.lerAcessos();
    }
}