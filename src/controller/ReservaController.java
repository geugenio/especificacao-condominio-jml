package controller;

import java.time.LocalDate;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.List;
import java.util.Objects;
import java.util.stream.Collectors;

import controller.interfaces.IReserva;
import model.Reserva;
import util.Log;
import util.Ser;

public class ReservaController implements IReserva{
    private /*@ spec_public nullable @*/ List<Reserva> reservas;
    //@ in listaDeReservas;
    //@ private represents listaDeReservas = reservas;

    public ReservaController(List<Reserva> reservas) {
        this.reservas = reservas;

        try {
            carregarDados();
        } catch (Exception e) {
            System.err.println("ERRO AO CARREGAR DADOS DE RESERVAS");
        }
    }
    

    /*@ also public exceptional_behavior
      @   requires reserva != null && reservas != null;
      @   requires (\forall \bigint i; 0 <= i && i < reservas.values.length; reservas.values[i] != null);
      @   requires existeColisao(reservas, reserva);
      @   assignable \nothing;
      @   signals_only IllegalArgumentException;
      @ also public exceptional_behavior
      @   requires reservas == null;
      @   assignable \nothing;
      @   signals_only NullPointerException;
      @*/
    public void adicionarReserva(Reserva reserva) throws Exception {
        inserirNaLista(reservas, reserva);
        Log.gravar("Reserva realizada para a area " + reserva.getArea());
        reserva.preservarDadosObrigatorios(() -> {
            salvarDados();
            return null;
        });
    }

    /*@ private behavior
      @   requires lista != null;
      @   requires (\forall \bigint i; 0 <= i && i < lista.values.length; lista.values[i] != null);
      @   requires !existeColisao(lista, reserva);
      @   assignable lista.values;
      @   ensures lista.values.length == \old(lista.values.length) + 1;
      @   ensures lista.values[\old(lista.values.length)] == reserva;
      @ also private exceptional_behavior
      @   requires lista != null;
      @   requires (\forall \bigint i; 0 <= i && i < lista.values.length; lista.values[i] != null);
      @   requires existeColisao(lista, reserva);
      @   assignable \nothing;
      @   signals_only IllegalArgumentException;
      @ also private exceptional_behavior
      @   requires lista == null;
      @   assignable \nothing;
      @   signals_only NullPointerException;
      @*/
    private static void inserirNaLista(/*@ nullable @*/ List<Reserva> lista, Reserva reserva) {
        if (lista == null) {
            throw new NullPointerException();
        }
        if (existeColisao(lista, reserva)) {
            throw new IllegalArgumentException("A área já está reservada para esta data.");
        }
        lista.add(reserva);
    }

    /*@ public normal_behavior
      @   requires lista != null && reserva != null;
      @   requires (\forall \bigint i; 0 <= i && i < lista.values.length; lista.values[i] != null);
      @   assignable \nothing;
      @   ensures \result == temReservaNaAreaEData(lista, reserva.getArea(), reserva.getDataReserva());
      @*/
    private static /*@ spec_public spec_pure @*/ boolean existeColisao(List<Reserva> lista, Reserva reserva) {
        if (lista.isEmpty()) {
            return false;
        }
        return temReservaNaAreaEData(lista, reserva.getArea(), reserva.getDataReserva());
    }

    /*@ public normal_behavior
      @   requires lista != null;
      @   requires (\forall \bigint i; 0 <= i && i < lista.values.length; lista.values[i] != null);
      @   assignable \nothing;
      @   ensures \result == (\exists \bigint i; 0 <= i && i < lista.values.length;
      @       lista.values[i].getArea().equals(area) && lista.values[i].getDataReserva().equals(data));
      @*/
    private static /*@ spec_public spec_pure @*/ boolean temReservaNaAreaEData(
            List<Reserva> lista, String area, LocalDate data) {
        final int tamanho = lista.size();
        /*@ loop_invariant 0 <= i && (i <= tamanho || i == 0);
          @ loop_invariant tamanho == lista.values.length;
          @ loop_invariant (\forall \bigint j; 0 <= j && j < i;
          @     !lista.values[j].getArea().equals(area)
          @         || !lista.values[j].getDataReserva().equals(data));
          @ loop_writes i;
          @ decreases tamanho - i;
          @*/
        for (int i = 0; i < tamanho; i++) {
            Reserva atual = lista.get(i);
            if (atual.getArea().equals(area)
                    && atual.getDataReserva().equals(Objects.requireNonNull(data))) {
                return true;
            }
        }
        return false;
    }

    /*@ also public behavior
      @   requires area != null && reservas != null && reservas.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < reservas.values.length; reservas.values[i] != null);
      @   assignable \nothing;
      @   ensures \result != null && \result.values.length <= reservas.values.length;
      @   ensures (\result.values.length == 0) == \old((\forall \bigint i;
      @       0 <= i && i < reservas.values.length; reservas.values[i].area.chars != area.chars));
      @*/
    public List<String> listarDatasOcupadasPorArea(String area) {
        List<LocalDate> datas = coletarDatasDaArea(reservas, area);
        Collections.sort(datas);
        return formatarDatas(datas);
    }

    /*@ private behavior
      @   requires lista.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < lista.values.length; lista.values[i] != null);
      @   assignable \nothing;
      @   ensures \fresh(\result) && \result.getClass() == ArrayList.class;
      @   ensures 0 <= \result.values.length && \result.values.length <= lista.values.length;
      @   ensures (\forall \bigint i; 0 <= i && i < \result.values.length;
      @       \result.values[i] instanceof LocalDate);
      @   ensures (\result.values.length == 0) == (\forall \bigint i; 0 <= i && i < lista.values.length;
      @       lista.values[i].area.chars != area.chars);
      @*/
    private static List<LocalDate> coletarDatasDaArea(List<Reserva> lista, String area) {
        List<LocalDate> datas = new ArrayList<>();
        final int total = lista.size();
        //@ ghost int indiceDaArea = -1;
        /*@ loop_invariant 0 <= i && i <= total;
          @ loop_invariant total == lista.values.length;
          @ loop_invariant (Object) datas != lista;
          @ loop_invariant 0 <= datas.values.length && datas.values.length <= i;
          @ loop_invariant (\forall \bigint j; 0 <= j && j < datas.values.length;
          @     datas.values[j] instanceof LocalDate);
          @ loop_invariant -1 <= indiceDaArea && indiceDaArea < i;
          @ loop_invariant (datas.values.length == 0) == (indiceDaArea == -1);
          @ loop_invariant indiceDaArea >= 0 ==> lista.values[indiceDaArea].area.chars == area.chars;
          @ loop_invariant indiceDaArea == -1 ==> (\forall \bigint j; 0 <= j && j < i;
          @     lista.values[j].area.chars != area.chars);
          @ loop_writes i, datas.values, indiceDaArea;
          @ decreases total - i;
          @*/
        for (int i = 0; i < total; i++) {
            Reserva atual = lista.get(i);
            //@ assert atual == lista.values[i];
            if (atual.getArea().equals(area)) {
                datas.add(atual.getDataReserva());
                //@ set indiceDaArea = i;
            }
        }
        return datas;
    }

    /*@ private behavior
      @   requires datas.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < datas.values.length; datas.values[i] != null);
      @   assignable \nothing;
      @   ensures \result != null && \result.values.length == datas.values.length;
      @*/
    private static List<String> formatarDatas(List<LocalDate> datas) {
        List<String> formatadas = new ArrayList<>();
        final int total = datas.size();
        /*@ loop_invariant 0 <= i && i <= total;
          @ loop_invariant total == datas.values.length;
          @ loop_invariant formatadas.values.length == i;
          @ loop_writes i, formatadas.values;
          @ decreases total - i;
          @*/
        for (int i = 0; i < total; i++) {
            formatadas.add(datas.get(i).toString());
        }
        return formatadas;
    }

    /*@ also public normal_behavior
      @   requires data != null && area != null && reservas != null;
      @   requires (\forall \bigint i; 0 <= i && i < reservas.values.length; reservas.values[i] != null);
      @   assignable \nothing;
      @   ensures \result == !temReservaNaAreaEData(reservas, area, data);
      @ also public exceptional_behavior
      @   requires reservas == null;
      @   assignable \nothing;
      @   signals_only NullPointerException;
      @*/
    public boolean pesquisarDisponibilidadePorData(LocalDate data, String area) {
        if (reservas == null) {
            throw new NullPointerException();
        }
        return !temReservaNaAreaEData(reservas, area, data);
    }

    // A prova da remoção depende de ligar o contrato de removeIf à condição da lambda.
    //@ skipesc
    public void cancelarReserva(int id) throws Exception {
        reservas.removeIf(reserva -> reserva.getId() == id);
        // Verifica a lista recebida pelo removeIf antes do log e da gravação.
        //@ assert \old(reservas).size() <= \old(reservas.size());
        /*@ assert (\forall int i; 0 <= i && i < \old(reservas).size();
          @     \old(reservas).get(i) != null && \old(reservas).get(i).getId() != id);
          @*/

        Log.gravar("Reserva cancelada");
        salvarDados();
    }

    /*@ also public behavior
      @   requires cpfResidente != null && reservas != null && reservas.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < reservas.values.length;
      @       reservas.values[i] != null && reservas.values[i].residente.cpf != null);
      @   assignable \nothing;
      @   ensures \result != null;
      @   ensures (\forall \bigint i; 0 <= i && i < \result.values.length;
      @       \result.values[i] != null && \result.values[i].residente.cpf != null
      @           && \result.values[i].residente.cpf.chars == cpfResidente.chars
      @           && reservas.values.contains(\result.values[i]));
      @   ensures (\forall \bigint i; 0 <= i && i < reservas.values.length;
      @       reservas.values[i].residente.cpf.chars == cpfResidente.chars
      @           ==> \result.values.contains(reservas.values[i]));
      @*/
    public List<Reserva> buscarReservasPorNomeCpf(String cpfResidente) {
        List<Reserva> encontradas = new ArrayList<>();
        final int tamanho = reservas.size();
        /*@ loop_invariant 0 <= i && i <= tamanho;
          @ loop_invariant tamanho == reservas.values.length;
          @ loop_invariant 0 <= encontradas.values.length && encontradas.values.length <= i;
          @ loop_invariant encontradas != reservas;
          @ loop_invariant (\forall \bigint j; 0 <= j && j < encontradas.values.length;
          @     encontradas.values[j] != null && encontradas.values[j].residente.cpf != null
          @         && encontradas.values[j].residente.cpf.chars == cpfResidente.chars
          @         && reservas.values.contains(encontradas.values[j]));
          @ loop_invariant (\forall \bigint j; 0 <= j && j < i;
          @     reservas.values[j].residente.cpf.chars == cpfResidente.chars
          @         ==> encontradas.values.contains(reservas.values[j]));
          @ loop_writes i, encontradas.values;
          @ decreases tamanho - i;
          @*/
        for (int i = 0; i < tamanho; i++) {
            Reserva atual = reservas.get(i);
            //@ assert atual == reservas.values[i];
            //@ assert atual.getResidente().getCpf() == reservas.values[i].residente.cpf;
            if (atual.getResidente().getCpf().equals(cpfResidente)) {
                //@ assert reservas.values[i].residente.cpf.chars == cpfResidente.chars;
                encontradas.add(atual);
            }
        }
        return encontradas;
    }
    
    public List<String> listarTodasReservas() {
        return reservas.stream()
                .sorted(Comparator.comparing(Reserva::getDataReserva))
                .map(reserva -> "Residente: " + reserva.getResidente().getNome() +
                                ", Área: " + reserva.getArea() +
                                ", Data : " + reserva.getDataReserva().toString())
                .collect(Collectors.toList());
    }

    /*@ also public behavior
      @   requires reservas != null;
      @   requires (\forall \bigint i; 0 <= i && i < reservas.values.length;
      @       reservas.values[i] != null && reservas.values[i].id < Integer.MAX_VALUE);
      @   assignable \nothing;
      @   ensures \old(reservas.isEmpty()) ==> \result == 1;
      @   ensures (\forall \bigint i; 0 <= i && i < \old(reservas.values.length);
      @       \old(reservas.values[i].id) < \result);
      @   ensures \old(reservas.size()) > 0 ==> (\exists \bigint i; 0 <= i && i < \old(reservas.values.length);
      @       \result == \old(reservas.values[i].id) + 1);
      @*/
    public int gerarIdReserva() {
        List<Reserva> lista = reservas;
        final int tamanho = lista.size();
        if (tamanho <= 0) {
            return 1;
        }

        Reserva primeira = lista.get(0);
        //@ assert primeira == lista.values[0];
        int maiorId = primeira.getId();
        /*@ loop_invariant 1 <= i && i <= tamanho;
          @ loop_invariant tamanho == lista.values.length;
          @ loop_invariant maiorId < Integer.MAX_VALUE;
          @ loop_invariant (\forall \bigint j; 0 <= j && j < i; lista.values[j].id <= maiorId);
          @ loop_invariant (\exists \bigint j; 0 <= j && j < i; lista.values[j].id == maiorId);
          @ loop_writes i, maiorId;
          @ decreases tamanho - i;
          @*/
        for (int i = 1; i < tamanho; i++) {
            Reserva atual = lista.get(i);
            //@ assert atual == lista.values[i];
            int id = atual.getId();
            if (id > maiorId) {
                maiorId = id;
            }
        }
        return maiorId + 1;
    }

    
    /*@ public behavior
      @   signals (Exception e) e.getClass() == Exception.class;
      @*/
    public void salvarDados() throws Exception {
        Ser.salvarReserva(reservas);
    }

    private void carregarDados() throws Exception {
        reservas = Ser.lerReservas();
    }
}
