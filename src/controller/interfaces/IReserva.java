package controller.interfaces;

import java.time.LocalDate;
import java.util.List;

import model.Reserva;

public interface IReserva {
    //@ public model instance nullable List<Reserva> listaDeReservas;


    /*@ public normal_behavior
      @   requires listaDeReservas != null;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeReservas.values.length;
      @       listaDeReservas.values[i] != null);
      @   ensures \result == (\exists \bigint i; 0 <= i && i < listaDeReservas.values.length;
      @       listaDeReservas.values[i].getArea().equals(area)
      @           && listaDeReservas.values[i].getDataReserva().equals(data));
      @   public model spec_pure boolean temReservaNaAreaEData(String area, LocalDate data);
      @*/

    /*@ public behavior
      @   requires reserva != null && listaDeReservas != null;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeReservas.values.length;
      @       listaDeReservas.values[i] != null);
      @   requires !temReservaNaAreaEData(reserva.getArea(), reserva.getDataReserva());
      @ also public exceptional_behavior
      @   requires reserva != null && listaDeReservas != null;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeReservas.values.length;
      @       listaDeReservas.values[i] != null);
      @   requires temReservaNaAreaEData(reserva.getArea(), reserva.getDataReserva());
      @   assignable \nothing;
      @   signals_only IllegalArgumentException;
      @*/
    public abstract void adicionarReserva(Reserva reserva) throws Exception;

    /*@ public behavior
      @   requires area != null && listaDeReservas != null;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeReservas.values.length;
      @       listaDeReservas.values[i] != null);
      @   ensures \result != null && \result.size() <= \old(listaDeReservas.size());
      @   ensures \result.isEmpty() <==> \old((\forall \bigint i;
      @       0 <= i && i < listaDeReservas.values.length;
      @       !listaDeReservas.values[i].getArea().equals(area)));
      @*/
    public abstract List<String> listarDatasOcupadasPorArea(String area);

    /*@ public normal_behavior
      @   requires data != null && area != null && listaDeReservas != null;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeReservas.values.length;
      @       listaDeReservas.values[i] != null);
      @   assignable \nothing;
      @   ensures \result == !temReservaNaAreaEData(area, data);
      @*/
    public abstract boolean pesquisarDisponibilidadePorData(LocalDate data, String area);


    //@ public behavior
    //@ requires listaDeReservas != null;
    //@ requires (\forall int i; 0 <= i && i < listaDeReservas.size(); listaDeReservas.get(i) != null);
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
    public abstract int gerarIdReserva();

}
