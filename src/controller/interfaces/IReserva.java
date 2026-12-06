package controller.interfaces;

import java.time.LocalDate;
import java.util.List;

import model.Reserva;

public interface IReserva {
    //@ public model instance nullable List<Reserva> listaDeReservas;

    //@ public behavior
    //@ requires listaDeReservas == null || (\forall \bigint i;
    //@     0 <= i && i < listaDeReservas.values.length; listaDeReservas.values[i] != null);
    public abstract void adicionarReserva(Reserva reserva) throws Exception;

    //@ public behavior
    //@ requires listaDeReservas != null && listaDeReservas.size() >= 0;
    //@ requires (\forall \bigint i; 0 <= i && i < listaDeReservas.values.length; listaDeReservas.values[i] != null);
    public abstract List<String> listarDatasOcupadasPorArea(String area);

    //@ public behavior
    //@ requires listaDeReservas == null || (\forall \bigint i;
    //@     0 <= i && i < listaDeReservas.values.length; listaDeReservas.values[i] != null);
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
