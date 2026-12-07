package controller.interfaces;

import java.time.LocalDate;
import java.util.List;

import model.Residente;
import model.Visitante;

public interface IPessoa {
    //@ public model instance nullable List<Residente> listaDeResidentes;
    //@ public model instance nullable List<Visitante> listaDeVisitantes;

    /*@ public behavior
      @   requires listaDeResidentes != null && listaDeResidentes.size() >= 0 && residente.cpf != null;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeResidentes.values.length;
      @       listaDeResidentes.values[i] != null && listaDeResidentes.values[i].cpf != null && listaDeResidentes.values[i].bloco >= 0 && listaDeResidentes.values[i].apartamento >= 0);
      @   assignable listaDeResidentes.values, System.out.outputText, java.io.FileWriter.estadoDosArquivos;
      @   ensures \result ==> listaDeResidentes.values == \old(listaDeResidentes.values).append(residente);
      @   ensures !\result ==> listaDeResidentes.values == \old(listaDeResidentes.values);
      @*/
    public abstract boolean cadastrarResidente(Residente residente) throws Exception;

    /*@ public behavior
      @   requires listaDeVisitantes != null && listaDeVisitantes.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeVisitantes.values.length;
      @       listaDeVisitantes.values[i] != null && listaDeVisitantes.values[i].id >= 0);
      @   assignable listaDeVisitantes.values, System.out.outputText, java.io.FileWriter.estadoDosArquivos;
      @   ensures \result ==> listaDeVisitantes.values == \old(listaDeVisitantes.values).append(visitante);
      @   ensures !\result ==> listaDeVisitantes.values == \old(listaDeVisitantes.values);
      @*/
    public abstract boolean cadastrarVisitante(Visitante visitante) throws Exception;

    /*@ public normal_behavior
      @   requires listaDeResidentes != null && listaDeResidentes.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeResidentes.values.length;
      @       listaDeResidentes.values[i] != null && listaDeResidentes.values[i].cpf != null && listaDeResidentes.values[i].bloco >= 0 && listaDeResidentes.values[i].apartamento >= 0);
      @   assignable \nothing;
      @   ensures \result != null ==> listaDeResidentes.values.contains(\result)
      @       && \result.cpf != null && \result.cpf.equals(cpf);
      @   ensures \result == null ==> (\forall \bigint i; 0 <= i && i < listaDeResidentes.values.length;
      @       !(listaDeResidentes.values[i].cpf.equals(cpf)));
      @*/
    public abstract /*@ nullable @*/ Residente obterResidente(String cpf);

    /*@ public normal_behavior
      @   requires listaDeVisitantes != null && listaDeVisitantes.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeVisitantes.values.length;
      @       listaDeVisitantes.values[i] != null && listaDeVisitantes.values[i].id >= 0);
      @   assignable \nothing;
      @   ensures \result != null ==> \result.id == id && listaDeVisitantes.values.contains(\result);
      @   ensures \result == null ==> (\forall \bigint i; 0 <= i && i < listaDeVisitantes.values.length;
      @       listaDeVisitantes.values[i].id != id);
      @*/
    public abstract /*@ nullable @*/ Visitante obterVisitante(int id);

    /*@ public normal_behavior
      @   requires listaDeResidentes != null && listaDeResidentes.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeResidentes.values.length;
      @       listaDeResidentes.values[i] != null && listaDeResidentes.values[i].bloco >= 0 && listaDeResidentes.values[i].apartamento >= 0);
      @   assignable \nothing;
      @   ensures \result != null ==> listaDeResidentes.values.contains(\result)
      @       && \result.bloco == bloco && \result.apartamento == apartamento;
      @   ensures \result == null ==> (\forall \bigint i; 0 <= i && i < listaDeResidentes.values.length;
      @       !(listaDeResidentes.values[i].bloco == bloco && listaDeResidentes.values[i].apartamento == apartamento));
      @*/
    public abstract /*@ nullable @*/ Residente obterResidentePorBlocoEApartamento(int bloco, int apartamento);

    /*@ public normal_behavior
      @   requires listaDeVisitantes != null && listaDeVisitantes.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeVisitantes.values.length;
      @       listaDeVisitantes.values[i] != null && listaDeVisitantes.values[i].id >= 0);
      @   assignable \nothing;
      @   ensures \result != null ==> listaDeVisitantes.values.contains(\result)
      @       && \result.nome.equalsIgnoreCase(nome) && \result.contato.equals(telefone);
      @   ensures \result == null ==> (\forall \bigint i; 0 <= i && i < listaDeVisitantes.values.length;
      @       !(listaDeVisitantes.values[i].nome.equalsIgnoreCase(nome) && listaDeVisitantes.values[i].contato.equals(telefone)));
      @*/
    public abstract /*@ nullable @*/ Visitante obterVisitantePorNomeETelefone(String nome, String telefone);

    /*@ public normal_behavior
      @   requires listaDeResidentes != null && listaDeResidentes.size() >= 0;
      @   assignable \nothing;
      @   ensures \result != listaDeResidentes;
      @   ensures \result.size() == listaDeResidentes.size();
      @   ensures (\forall \bigint i; 0 <= i && i < listaDeResidentes.values.length;
      @       \result.values[i] == listaDeResidentes.values[i]);
      @*/
    public abstract List<Residente> listarResidentes();

    /*@ public normal_behavior
      @   requires listaDeVisitantes != null && listaDeVisitantes.size() >= 0;
      @   assignable \nothing;
      @   ensures \result != listaDeVisitantes;
      @   ensures \result.size() == listaDeVisitantes.size();
      @   ensures (\forall \bigint i; 0 <= i && i < listaDeVisitantes.values.length;
      @       \result.values[i] == listaDeVisitantes.values[i]);
      @*/
    public abstract List<Visitante> listarVisitantes();

    /*@ public behavior
      @   requires bloco > 0 && apto > 0;
      @   assignable residente.nome, residente.contato, residente.bloco,
      @       residente.apartamento, residente.dataNascimento, java.io.FileWriter.estadoDosArquivos;
      @   ensures residente.nome == nome && residente.contato == contato;
      @   ensures residente.bloco == bloco && residente.apartamento == apto;
      @   ensures residente.dataNascimento == dtaNascimento;
      @   signals_only Exception;
      @*/
    public abstract void atualizarResidente(Residente residente, String nome, String contato, int bloco, int apto, /*@ nullable @*/ LocalDate dtaNascimento) throws Exception;

    /*@ public behavior
      @   assignable visitante.nome, visitante.contato, java.io.FileWriter.estadoDosArquivos;
      @   ensures visitante.nome == nome && visitante.contato == telefone;
      @   signals_only Exception;
      @*/
    public abstract void atualizarVisitante(Visitante visitante, String nome, String telefone) throws Exception;

    /*@ public behavior
      @   requires listaDeResidentes != null && listaDeResidentes.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeResidentes.values.length;
      @       listaDeResidentes.values[i] != null && listaDeResidentes.values[i].cpf != null && listaDeResidentes.values[i].bloco >= 0 && listaDeResidentes.values[i].apartamento >= 0);
      @   requires (\exists \bigint i; 0 <= i && i < listaDeResidentes.values.length;
      @       listaDeResidentes.values[i].cpf.equals(cpf));
      @*/
    public abstract void removerResidente(String cpf) throws Exception;

    /*@ public behavior
      @   requires listaDeVisitantes != null && listaDeVisitantes.size() >= 0;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeVisitantes.values.length;
      @       listaDeVisitantes.values[i] != null && listaDeVisitantes.values[i].id >= 0);
      @   requires (\exists \bigint i; 0 <= i && i < listaDeVisitantes.values.length;
      @       listaDeVisitantes.values[i].id == id);
      @*/
    public abstract void removerVisitante(int id) throws Exception;

    /*@ public normal_behavior
      @   requires listaDeVisitantes != null;
      @   requires (\forall \bigint i; 0 <= i && i < listaDeVisitantes.values.length;
      @       listaDeVisitantes.values[i] != null && listaDeVisitantes.values[i].id < Integer.MAX_VALUE);
      @   assignable \nothing;
      @   ensures \old(listaDeVisitantes.values.length) == 0 ==> \result == 1;
      @   ensures (\forall \bigint i; 0 <= i && i < \old(listaDeVisitantes.values.length);
      @       \old(listaDeVisitantes.values[i].id) < \result);
      @   ensures \old(listaDeVisitantes.values.length) > 0 ==> (\exists \bigint i;
      @       0 <= i && i < \old(listaDeVisitantes.values.length);
      @       \result == \old(listaDeVisitantes.values[i].id) + 1);
      @*/
    public abstract int gerarIdVisitante();

}
