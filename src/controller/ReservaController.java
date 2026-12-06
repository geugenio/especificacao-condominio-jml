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

    /*@ also public behavior
      @   requires reservas != null;
      @   requires (\forall int i; 0 <= i && i < reservas.size(); reservas.get(i) != null);
      @   ensures reservas != null && reservas.size() <= \old(reservas.size());
      @   ensures (\forall int i; 0 <= i && i < reservas.size(); reservas.get(i).getId() != id);
      @*/
    public void cancelarReserva(int id) throws Exception {
        reservas.removeIf(reserva -> reserva.getId() == id);

        Log.gravar("Reserva cancelada");
        salvarDados();
    }

    /*@ also public behavior
      @   requires cpfResidente != null && reservas != null;
      @   requires (\forall \bigint i; 0 <= i && i < reservas.values.length;
      @       reservas.values[i] != null && reservas.values[i].residente.cpf != null);
      @   assignable \nothing;
      @   ensures \result != null;
      @   ensures (\forall \bigint i; 0 <= i && i < \result.values.length;
      @       \result.values[i] != null && \result.values[i].residente.cpf != null
      @           && \result.values[i].residente.cpf.equals(cpfResidente)
      @           && (\exists \bigint j; 0 <= j && j < reservas.values.length;
      @               reservas.values[j] == \result.values[i]));
      @   ensures (\forall \bigint i; 0 <= i && i < reservas.values.length;
      @       reservas.values[i].residente.cpf.equals(cpfResidente)
      @           ==> (\exists \bigint j; 0 <= j && j < \result.values.length;
      @               \result.values[j] == reservas.values[i]));
      @*/
    public List<Reserva> buscarReservasPorNomeCpf(String cpfResidente) {
        List<Reserva> encontradas = new ArrayList<>();
        final int tamanho = reservas.size();
        /*@ loop_invariant 0 <= i && (i == 0 || i <= tamanho);
          @ loop_invariant tamanho == reservas.values.length;
          @ loop_invariant encontradas.values.length <= i;
          @ loop_invariant (\forall \bigint j; 0 <= j && j < encontradas.values.length;
          @     encontradas.values[j] != null && encontradas.values[j].residente.cpf != null
          @         && encontradas.values[j].residente.cpf.equals(cpfResidente)
          @         && (\exists \bigint k; 0 <= k && k < i;
          @             reservas.values[k] == encontradas.values[j]));
          @ loop_invariant (\forall \bigint j; 0 <= j && j < i;
          @     reservas.values[j].residente.cpf.equals(cpfResidente)
          @         ==> (\exists \bigint k; 0 <= k && k < encontradas.values.length;
          @             encontradas.values[k] == reservas.values[j]));
          @ loop_writes i, encontradas.values;
          @ decreases tamanho - i;
          @*/
        for (int i = 0; i < tamanho; i++) {
            Reserva atual = reservas.get(i);
            //@ assert atual == reservas.values[i];
            if (atual.getResidente().getCpf().equals(cpfResidente)) {
                encontradas.add(atual);
            }
        }
        return encontradas;
    }
    
    /*@ also public behavior
      @   requires reservas != null;
      @   requires (\forall int i; 0 <= i && i < reservas.size(); reservas.get(i) != null);
      @   assignable \nothing;
      @   ensures \result != null && \result.size() == reservas.size();
      @*/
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
      @   requires (\forall int i; 0 <= i && i < reservas.size();
      @       reservas.get(i) != null && reservas.get(i).getId() < Integer.MAX_VALUE);
      @   assignable \nothing;
      @   ensures reservas.isEmpty() ==> \result == 1;
      @   ensures !reservas.isEmpty() ==> (\exists int i; 0 <= i && i < reservas.size();
      @       \result == reservas.get(i).getId() + 1 &&
      @           (\forall int j; 0 <= j && j < reservas.size();
      @               reservas.get(j).getId() <= reservas.get(i).getId()));
      @*/
    public int gerarIdReserva(){
        return reservas.stream().mapToInt(Reserva::getId).max().orElse(0) + 1;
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
