package controller;

import java.time.LocalDate;
import java.util.ArrayList;
import java.util.Collections;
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
        if (!pesquisarDisponibilidadePorData(reserva.getDataReserva(), reserva.getArea())) {
            throw new IllegalArgumentException("A área já está reservada para esta data.");
        }

        reservas.add(reserva);
        Log.gravar("Reserva realizada para a area " + reserva.getArea());
        salvarDados();
    }

    public List<String> listarDatasOcupadasPorArea(String area) {
        List<LocalDate> datas = new ArrayList<>();
        final int tamanho = reservas.size();
        /*@ loop_invariant 0 <= i && i <= tamanho;
          @ loop_invariant tamanho == reservas.values.length;
          @ loop_invariant datas.values.length <= i;
          @ loop_invariant (\forall \bigint j; 0 <= j && j < datas.values.length;
          @     datas.values[j] instanceof LocalDate);
          @ loop_invariant (datas.values.length == 0) <==> (\forall \bigint j;
          @     0 <= j && j < i; reservas.values[j].area.chars != area.chars);
          @ loop_writes i, datas.values;
          @ decreases tamanho - i;
          @*/
        for (int i = 0; i < tamanho; i++) {
            Reserva atual = reservas.get(i);
            //@ assert atual == reservas.values[i];
            if (atual.getArea().equals(area)) {
                datas.add(atual.getDataReserva());
            }
        }

        Collections.sort(datas);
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

    public boolean pesquisarDisponibilidadePorData(LocalDate data, String area) {
        final int tamanho = reservas.size();
        /*@ loop_invariant 0 <= i && i <= tamanho;
          @ loop_invariant tamanho == reservas.values.length;
          @ loop_invariant (\forall \bigint j; 0 <= j && j < i;
          @     !(reservas.values[j].area.equals(area)
          @       && reservas.values[j].dataReserva.isEqual(data)));
          @ loop_writes i;
          @ decreases tamanho - i;
          @*/
        for (int i = 0; i < tamanho; i++) {
            Reserva atual = reservas.get(i);
            //@ assert atual == reservas.values[i];
            if (atual.getArea().equals(area) && atual.getDataReserva().isEqual(data)) {
                return false;
            }
        }
        return true;
    }


    public void cancelarReserva(int id) throws Exception {
        List<Reserva> lista = reservas;
        /*@ loop_invariant 0 <= i && i <= lista.values.length;
          @ loop_invariant lista.values.length <= \old(reservas.values.length);
          @ loop_invariant (\forall \bigint j; 0 <= j && j < lista.values.length;
          @     lista.values[j] != null && lista.values[j].residente != null
          @         && lista.values[j].area != null && lista.values[j].dataReserva != null);
          @ loop_invariant (\forall \bigint j; i <= j && j < lista.values.length;
          @     lista.values[j].id != id);
          @ loop_writes i, lista.objectState;
          @ decreases i;
          @*/
        for (int i = lista.size(); i > 0; i--) {
            int indice = i - 1;
            Reserva reserva = lista.get(indice);
            //@ assert reserva == lista.values[indice];
            if (reserva.getId() == id) {
                lista.remove(indice);
            }
        }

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
      @   assignable java.io.FileWriter.estadoDosArquivos;
      @   signals (Exception e) e.getClass() == Exception.class;
      @*/
    public void salvarDados() throws Exception {
        Ser.salvarReserva(reservas);
    }

    private void carregarDados() throws Exception {
        reservas = Ser.lerReservas();
    }
}
