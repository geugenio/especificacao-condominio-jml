package controller.interfaces;

import java.time.LocalDate;
import java.time.LocalDateTime;
import java.util.List;

import model.Acesso;
import model.Residente;
import model.Veiculo;
import model.Visitante;

public interface IAcesso {
    //@ public model instance nullable List<Acesso> listaDeAcessos;

    //@ public behavior
    //@   requires listaDeAcessos != null && listaDeAcessos.size() >= 0;
    //@   requires (\forall \bigint i; 0 <= i && i < listaDeAcessos.values.length;
    //@       listaDeAcessos.values[i] != null && listaDeAcessos.values[i].id < Integer.MAX_VALUE);
    //@   requires residente != null && entrada != null;
    public abstract void registrarEntradaResidente(Residente residente, LocalDateTime entrada) throws Exception;

    //@ public behavior
    //@   requires listaDeAcessos != null && listaDeAcessos.size() >= 0;
    //@   requires (\forall \bigint i; 0 <= i && i < listaDeAcessos.values.length;
    //@       listaDeAcessos.values[i] != null && listaDeAcessos.values[i].id < Integer.MAX_VALUE);
    //@   requires visitante != null && entrada != null;
    public abstract void registrarEntradaVisitante(Visitante visitante, LocalDateTime entrada) throws Exception;

    //@ public behavior
    //@   requires listaDeAcessos != null && listaDeAcessos.size() >= 0;
    //@   requires (\forall \bigint i; 0 <= i && i < listaDeAcessos.values.length;
    //@       listaDeAcessos.values[i] != null && listaDeAcessos.values[i].id < Integer.MAX_VALUE);
    //@   requires veiculo != null && entrada != null;
    public abstract void registrarEntradaVeiculo(Veiculo veiculo, LocalDateTime entrada) throws Exception;

    //@ public normal_behavior
    //@   requires listaDeAcessos != null && listaDeAcessos.size() >= 0;
    //@   requires (\forall \bigint i; 0 <= i && i < listaDeAcessos.values.length;
    //@       listaDeAcessos.values[i] != null);
    //@   assignable \nothing;
    public abstract List<Acesso> listarAcessos();

    //@ public normal_behavior
    //@   requires listaDeAcessos != null && listaDeAcessos.size() >= 0 && dia != null;
    //@   requires (\forall \bigint i; 0 <= i && i < listaDeAcessos.values.length;
    //@       listaDeAcessos.values[i] != null && listaDeAcessos.values[i].entrada != null);
    //@   assignable \nothing;
    public abstract List<Acesso> listarAcessosDia(LocalDate dia);

    //@ public normal_behavior
    //@   requires listaDeAcessos != null && listaDeAcessos.size() >= 0;
    //@   requires (\forall \bigint i; 0 <= i && i < listaDeAcessos.values.length;
    //@       listaDeAcessos.values[i] != null && listaDeAcessos.values[i].id < Integer.MAX_VALUE);
    //@   assignable \nothing;
    public abstract int gerarIdAcesso();

}
