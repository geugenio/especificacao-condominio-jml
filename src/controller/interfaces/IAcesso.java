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
    //@   ensures listaDeAcessos.values.length == \old(listaDeAcessos.values.length) + 1;
    //@   ensures (\forall \bigint i; 0 <= i && i < \old(listaDeAcessos.values.length);
    //@       listaDeAcessos.values[i] == \old(listaDeAcessos.values[i]));
    //@   ensures listaDeAcessos.values[\old(listaDeAcessos.values.length)] != null;
    //@   ensures listaDeAcessos.values[\old(listaDeAcessos.values.length)].residente == residente;
    //@   ensures listaDeAcessos.values[\old(listaDeAcessos.values.length)].visitante == null;
    //@   ensures listaDeAcessos.values[\old(listaDeAcessos.values.length)].veiculo == null;
    //@   ensures listaDeAcessos.values[\old(listaDeAcessos.values.length)].entrada == entrada;
    //@   ensures (\forall \bigint i; 0 <= i && i < \old(listaDeAcessos.values.length);
    //@       \old(listaDeAcessos.values[i].id) < listaDeAcessos.values[\old(listaDeAcessos.values.length)].id);
    public abstract void registrarEntradaResidente(Residente residente, LocalDateTime entrada) throws Exception;

    //@ public behavior
    //@   requires listaDeAcessos != null && listaDeAcessos.size() >= 0;
    //@   requires (\forall \bigint i; 0 <= i && i < listaDeAcessos.values.length;
    //@       listaDeAcessos.values[i] != null && listaDeAcessos.values[i].id < Integer.MAX_VALUE);
    //@   requires visitante != null && entrada != null;
    //@   ensures listaDeAcessos.values.length == \old(listaDeAcessos.values.length) + 1;
    //@   ensures (\forall \bigint i; 0 <= i && i < \old(listaDeAcessos.values.length);
    //@       listaDeAcessos.values[i] == \old(listaDeAcessos.values[i]));
    //@   ensures listaDeAcessos.values[\old(listaDeAcessos.values.length)] != null;
    //@   ensures listaDeAcessos.values[\old(listaDeAcessos.values.length)].visitante == visitante;
    //@   ensures listaDeAcessos.values[\old(listaDeAcessos.values.length)].residente == null;
    //@   ensures listaDeAcessos.values[\old(listaDeAcessos.values.length)].veiculo == null;
    //@   ensures listaDeAcessos.values[\old(listaDeAcessos.values.length)].entrada == entrada;
    //@   ensures (\forall \bigint i; 0 <= i && i < \old(listaDeAcessos.values.length);
    //@       \old(listaDeAcessos.values[i].id) < listaDeAcessos.values[\old(listaDeAcessos.values.length)].id);
    public abstract void registrarEntradaVisitante(Visitante visitante, LocalDateTime entrada) throws Exception;

    //@ public behavior
    //@   requires listaDeAcessos != null && listaDeAcessos.size() >= 0;
    //@   requires (\forall \bigint i; 0 <= i && i < listaDeAcessos.values.length;
    //@       listaDeAcessos.values[i] != null && listaDeAcessos.values[i].id < Integer.MAX_VALUE);
    //@   requires veiculo != null && entrada != null;
    //@   ensures listaDeAcessos.values.length == \old(listaDeAcessos.values.length) + 1;
    //@   ensures (\forall \bigint i; 0 <= i && i < \old(listaDeAcessos.values.length);
    //@       listaDeAcessos.values[i] == \old(listaDeAcessos.values[i]));
    //@   ensures listaDeAcessos.values[\old(listaDeAcessos.values.length)] != null;
    //@   ensures listaDeAcessos.values[\old(listaDeAcessos.values.length)].veiculo == veiculo;
    //@   ensures listaDeAcessos.values[\old(listaDeAcessos.values.length)].residente == null;
    //@   ensures listaDeAcessos.values[\old(listaDeAcessos.values.length)].visitante == null;
    //@   ensures listaDeAcessos.values[\old(listaDeAcessos.values.length)].entrada == entrada;
    //@   ensures (\forall \bigint i; 0 <= i && i < \old(listaDeAcessos.values.length);
    //@       \old(listaDeAcessos.values[i].id) < listaDeAcessos.values[\old(listaDeAcessos.values.length)].id);
    public abstract void registrarEntradaVeiculo(Veiculo veiculo, LocalDateTime entrada) throws Exception;

    //@ public normal_behavior
    //@   requires listaDeAcessos != null && listaDeAcessos.size() >= 0;
    //@   requires (\forall \bigint i; 0 <= i && i < listaDeAcessos.values.length;
    //@       listaDeAcessos.values[i] != null);
    //@   assignable \nothing;
    //@   ensures \result != null && \result != listaDeAcessos;
    //@   ensures \result.values.length == listaDeAcessos.values.length;
    //@   ensures (\forall \bigint i; 0 <= i && i < listaDeAcessos.values.length;
    //@       \result.values[i] == listaDeAcessos.values[i]);
    public abstract List<Acesso> listarAcessos();

    //@ public normal_behavior
    //@   requires listaDeAcessos != null && listaDeAcessos.size() >= 0 && dia != null;
    //@   requires (\forall \bigint i; 0 <= i && i < listaDeAcessos.values.length;
    //@       listaDeAcessos.values[i] != null && listaDeAcessos.values[i].entrada != null);
    //@   assignable \nothing;
    //@   ensures \result != null;
    //@   ensures \result.values.length <= listaDeAcessos.values.length;
    //@   ensures (\forall \bigint i; 0 <= i && i < \result.values.length;
    //@       \result.values[i] != null && listaDeAcessos.values.contains(\result.values[i]));
    public abstract List<Acesso> listarAcessosDia(LocalDate dia);

    //@ public normal_behavior
    //@   requires listaDeAcessos != null && listaDeAcessos.size() >= 0;
    //@   requires (\forall \bigint i; 0 <= i && i < listaDeAcessos.values.length;
    //@       listaDeAcessos.values[i] != null && listaDeAcessos.values[i].id < Integer.MAX_VALUE);
    //@   assignable \nothing;
    //@   ensures \result >= 1;
    //@   ensures \old(listaDeAcessos.isEmpty()) ==> \result == 1;
    //@   ensures (\forall \bigint i; 0 <= i && i < \old(listaDeAcessos.values.length);
    //@       \old(listaDeAcessos.values[i].id) < \result);
    //@   ensures !\old(listaDeAcessos.isEmpty()) ==> (\exists \bigint i; 0 <= i && i < \old(listaDeAcessos.values.length);
    //@       \result == \old(listaDeAcessos.values[i].id) + 1);
    public abstract int gerarIdAcesso();

}
