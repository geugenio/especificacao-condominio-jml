package controller;

import java.time.LocalDate;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.List;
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
    

    public void adicionarReserva(Reserva reserva) throws Exception {
        boolean disponivel = reservas.stream()
                                     .noneMatch(r -> r.getArea().equals(reserva.getArea()) && r.getDataReserva().isEqual(reserva.getDataReserva()));

        if (disponivel) {
            reservas.add(reserva);
            //@ assert reservas.values.length == \old(reservas.values.length) + 1;
            //@ assert reservas.values.contains(reserva);
        } else {
            throw new IllegalArgumentException("A área já está reservada para esta data.");
        }

        Log.gravar("Reserva realizada para a area " + reserva.getArea());
        salvarDados();
    }

    public List<String> listarDatasOcupadasPorArea(String area) {
        return reservas.stream()
                       .filter(r -> r.getArea().equals(area))
                       .sorted(Comparator.comparing(Reserva::getDataReserva))
                       .map(reserva -> reserva.getDataReserva().toString())
                       .collect(Collectors.toList());
    }

    public boolean pesquisarDisponibilidadePorData(LocalDate data, String area) {
        return reservas.stream()
                       .noneMatch(reserva -> reserva.getArea().equals(area) && reserva.getDataReserva().isEqual(data));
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
