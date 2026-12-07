package controller.interfaces;

import java.time.LocalDate;
import java.util.List;

import model.Reserva;

public interface IReserva {
    //@ public model instance nullable List<Reserva> listaDeReservas;


    /*@ public normal_behavior
      @   requires listaDeReservas != null && listaDeReservas.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeReservas.values.length;
      @       listaDeReservas.values[i] != null && listaDeReservas.values[i].area != null
      @           && listaDeReservas.values[i].dataReserva != null);
      @   ensures \result == (\exists \bigint i; 0 <= i && i < listaDeReservas.values.length;
      @       listaDeReservas.values[i].area.equals(area)
      @           && listaDeReservas.values[i].dataReserva.isEqual(data));
      @   public model spec_pure boolean temReservaNaAreaEData(String area, LocalDate data);
      @*/

    /*@ public behavior
      @   requires reserva != null && listaDeReservas != null && listaDeReservas.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeReservas.values.length;
      @       listaDeReservas.values[i] != null && listaDeReservas.values[i].residente != null
      @           && listaDeReservas.values[i].area != null && listaDeReservas.values[i].dataReserva != null);
      @   requires !temReservaNaAreaEData(reserva.area, reserva.dataReserva);
      @   assignable listaDeReservas.values, java.io.FileWriter.estadoDosArquivos;
      @   ensures listaDeReservas.values == \old(listaDeReservas.values).append(reserva);
      @ also public exceptional_behavior
      @   requires reserva != null && listaDeReservas != null && listaDeReservas.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeReservas.values.length;
      @       listaDeReservas.values[i] != null && listaDeReservas.values[i].residente != null
      @           && listaDeReservas.values[i].area != null && listaDeReservas.values[i].dataReserva != null);
      @   requires temReservaNaAreaEData(reserva.area, reserva.dataReserva);
      @   assignable \nothing;
      @   signals_only IllegalArgumentException;
      @*/
    public abstract void adicionarReserva(Reserva reserva) throws Exception;

    /*@ public behavior
      @   requires area != null && listaDeReservas != null && listaDeReservas.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeReservas.values.length;
      @       listaDeReservas.values[i] != null && listaDeReservas.values[i].residente != null
      @           && listaDeReservas.values[i].area != null && listaDeReservas.values[i].dataReserva != null);
      @   assignable \nothing;
      @   ensures \result != null && \result.values.length <= \old(listaDeReservas.values.length);
      @   ensures (\result.values.length == 0) <==> \old((\forall \bigint i;
      @       0 <= i && i < listaDeReservas.values.length;
      @       listaDeReservas.values[i].area.chars != area.chars));
      @*/
    public abstract List<String> listarDatasOcupadasPorArea(String area);

    /*@ public normal_behavior
      @   requires data != null && area != null && listaDeReservas != null && listaDeReservas.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeReservas.values.length;
      @       listaDeReservas.values[i] != null && listaDeReservas.values[i].residente != null
      @           && listaDeReservas.values[i].area != null && listaDeReservas.values[i].dataReserva != null);
      @   assignable \nothing;
      @   ensures \result == !temReservaNaAreaEData(area, data);
      @*/
    public abstract boolean pesquisarDisponibilidadePorData(LocalDate data, String area);


    /*@ public behavior
      @   requires listaDeReservas != null && listaDeReservas.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeReservas.values.length;
      @       listaDeReservas.values[i] != null && listaDeReservas.values[i].residente != null
      @           && listaDeReservas.values[i].area != null && listaDeReservas.values[i].dataReserva != null);
      @   assignable listaDeReservas.objectState, java.io.FileWriter.estadoDosArquivos;
      @   ensures listaDeReservas.values.length <= \old(listaDeReservas.values.length);
      @   ensures (\forall \bigint i; 0 <= i && i < listaDeReservas.values.length;
      @       listaDeReservas.values[i] != null && listaDeReservas.values[i].id != id);
      @*/
    public abstract void cancelarReserva(int id) throws Exception;

    //@ public behavior
    //@ requires listaDeReservas != null && listaDeReservas.size() >= 0 && (\forall \bigint i;
    //@     0 <= i && i < listaDeReservas.values.length;
    //@     listaDeReservas.values[i] != null && listaDeReservas.values[i].residente.cpf != null);
    public abstract List<Reserva> buscarReservasPorNomeCpf(String cpfResidente);

    //@ public behavior
    //@ requires listaDeReservas != null;
    //@ requires (\forall int i; 0 <= i && i < listaDeReservas.size(); listaDeReservas.get(i) != null);
    //@ ensures \result != null;
    //@ ensures \result.size() == \old(listaDeReservas.size());
    public abstract List<String> listarTodasReservas();

    //@ public behavior
    //@ requires listaDeReservas != null;
    //@ requires (\forall \bigint i; 0 <= i && i < listaDeReservas.values.length;
    //@     listaDeReservas.values[i] != null && listaDeReservas.values[i].id < Integer.MAX_VALUE);
    //@ ensures \old(listaDeReservas.isEmpty()) ==> \result == 1;
    //@ ensures (\forall \bigint i; 0 <= i && i < \old(listaDeReservas.values.length);
    //@     \old(listaDeReservas.values[i].id) < \result);
    //@ ensures \old(listaDeReservas.size()) > 0 ==> (\exists \bigint i; 0 <= i && i < \old(listaDeReservas.values.length);
    //@     \result == \old(listaDeReservas.values[i].id) + 1);
    public abstract int gerarIdReserva();

}
