package controller;

import java.time.LocalDate;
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
      @   //-RAC@ requires (\forall \bigint i; 0 <= i && i < reservas.values.length; reservas.values[i] != null);
      @   //+RAC@ requires (\forall int i; 0 <= i && i < reservas.size(); reservas.get(i) != null);
      @   //-RAC@ requires (\exists \bigint i; 0 <= i && i < reservas.values.length;
      @   //-RAC@     reservas.values[i].area.chars == reserva.area.chars
      @   //-RAC@         && reservas.values[i].dataReserva.year == reserva.dataReserva.year
      @   //-RAC@         && reservas.values[i].dataReserva.month == reserva.dataReserva.month
      @   //-RAC@         && reservas.values[i].dataReserva.day == reserva.dataReserva.day);
      @   //+RAC@ requires (\exists int i; 0 <= i && i < reservas.size();
      @   //+RAC@     reservas.get(i).getArea().equals(reserva.getArea())
      @   //+RAC@         && reservas.get(i).getDataReserva().equals(reserva.getDataReserva()));
      @   assignable \nothing;
      @   signals_only IllegalArgumentException;
      @ also public exceptional_behavior
      @   requires reservas == null;
      @   assignable \nothing;
      @   signals_only NullPointerException;
      @*/
    public void adicionarReserva(Reserva reserva) throws Exception {
        if (reservas == null) {
            throw new NullPointerException();
        }
        if (existeColisao(reservas, reserva)) {
            throw new IllegalArgumentException("A área já está reservada para esta data.");
        }

        //@ ghost int tamanhoAntesDaInsercao = reservas.size();
        reservas.add(reserva);
        //@ assert reservas.size() == (long) tamanhoAntesDaInsercao + 1;
        //@ assert reservas.get(tamanhoAntesDaInsercao) == reserva;

        Log.gravar("Reserva realizada para a area " + reserva.getArea());
        salvarDados();
    }

    /*@ private normal_behavior
      @   requires lista != null && reserva != null;
      @   //-RAC@ requires (\forall \bigint i; 0 <= i && i < lista.values.length; lista.values[i] != null);
      @   //+RAC@ requires (\forall int i; 0 <= i && i < lista.size(); lista.get(i) != null);
      @   assignable \nothing;
      @   //-RAC@ ensures \result == (\exists \bigint i; 0 <= i && i < lista.values.length;
      @   //-RAC@     lista.values[i].area.chars == reserva.area.chars
      @   //-RAC@         && lista.values[i].dataReserva.year == reserva.dataReserva.year
      @   //-RAC@         && lista.values[i].dataReserva.month == reserva.dataReserva.month
      @   //-RAC@         && lista.values[i].dataReserva.day == reserva.dataReserva.day);
      @   //+RAC@ ensures \result == (\exists int i; 0 <= i && i < lista.size();
      @   //+RAC@     lista.get(i).getArea().equals(reserva.getArea())
      @   //+RAC@         && lista.get(i).getDataReserva().equals(reserva.getDataReserva()));
      @*/
    private static boolean existeColisao(List<Reserva> lista, Reserva reserva) {
        final int tamanho = lista.size();
        /*@ loop_invariant 0 <= i && (i <= tamanho || i == 0);
          @ //-RAC@ loop_invariant tamanho == lista.values.length;
          @ //-RAC@ loop_invariant (\forall \bigint j; 0 <= j && j < i && j < lista.values.length;
          @ //-RAC@     lista.values[j].area.chars != reserva.area.chars
          @ //-RAC@         || lista.values[j].dataReserva.year != reserva.dataReserva.year
          @ //-RAC@         || lista.values[j].dataReserva.month != reserva.dataReserva.month
          @ //-RAC@         || lista.values[j].dataReserva.day != reserva.dataReserva.day);
          @ //+RAC@ loop_invariant (\forall int j; 0 <= j && j < i && j < tamanho;
          @ //+RAC@     !lista.get(j).getArea().equals(reserva.getArea())
          @ //+RAC@         || !lista.get(j).getDataReserva().equals(reserva.getDataReserva()));
          @ loop_writes i;
          @ decreases tamanho - i;
          @*/
        for (int i = 0; i < tamanho; i++) {
            Reserva atual = lista.get(i);
            if (atual.getArea().equals(reserva.getArea())
                    && atual.getDataReserva().equals(Objects.requireNonNull(reserva.getDataReserva()))) {
                //-RAC@ assert (\exists \bigint j; 0 <= j && j < lista.values.length; j == i
                //-RAC@     && lista.values[j].area.chars == reserva.area.chars
                //-RAC@     && lista.values[j].dataReserva.year == reserva.dataReserva.year
                //-RAC@     && lista.values[j].dataReserva.month == reserva.dataReserva.month
                //-RAC@     && lista.values[j].dataReserva.day == reserva.dataReserva.day);
                //+RAC@ assert (\exists int j; 0 <= j && j < tamanho; j == i
                //+RAC@     && lista.get(j).getArea().equals(reserva.getArea())
                //+RAC@     && lista.get(j).getDataReserva().equals(reserva.getDataReserva()));
                return true;
            }
        }
        return false;
    }

    /*@ also public behavior
      @   requires area != null;
      @   requires reservas != null;
      @   requires (\forall int i; 0 <= i && i < reservas.size(); reservas.get(i) != null);
      @   assignable \nothing;
      @   ensures \result != null && \result.size() <= reservas.size();
      @   ensures \result.isEmpty() == (\forall int i; 0 <= i && i < reservas.size();
      @       !reservas.get(i).getArea().equals(area));
      @*/
    public List<String> listarDatasOcupadasPorArea(String area) {
        return reservas.stream()
                       .filter(r -> r.getArea().equals(area))
                       .sorted(Comparator.comparing(Reserva::getDataReserva))
                       .map(reserva -> reserva.getDataReserva().toString())
                       .collect(Collectors.toList());
    }

    /*@ also public behavior
      @   requires data != null && area != null;
      @   requires reservas != null;
      @   requires (\forall int i; 0 <= i && i < reservas.size(); reservas.get(i) != null);
      @   assignable \nothing;
      @   ensures \result == (\forall int i; 0 <= i && i < reservas.size();
      @       !reservas.get(i).getArea().equals(area) || !reservas.get(i).getDataReserva().equals(data));
      @*/
    public boolean pesquisarDisponibilidadePorData(LocalDate data, String area) {
        return reservas.stream()
                       .noneMatch(reserva -> reserva.getArea().equals(area) && reserva.getDataReserva().isEqual(data));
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
      @   requires cpfResidente != null;
      @   requires reservas != null;
      @   requires (\forall int i; 0 <= i && i < reservas.size();
      @       reservas.get(i) != null && reservas.get(i).getResidente().getCpf() != null);
      @   assignable \nothing;
      @   ensures \result != null;
      @   ensures (\forall int i; 0 <= i && i < \result.size();
      @       \result.get(i) != null && reservas.contains(\result.get(i))
      @           && \result.get(i).getResidente().getCpf() != null
      @           && \result.get(i).getResidente().getCpf().equals(cpfResidente));
      @   ensures (\forall int i; 0 <= i && i < reservas.size();
      @       reservas.get(i).getResidente().getCpf().equals(cpfResidente)
      @           ==> \result.contains(reservas.get(i)));
      @*/
    public List<Reserva> buscarReservasPorNomeCpf(String cpfResidente) {
        return reservas.stream()
                       .filter(reserva -> reserva.getResidente().getCpf().equals(cpfResidente))
                       .collect(Collectors.toList());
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
