package controller.interfaces;

import java.util.List;

import model.Veiculo;

public interface IVeiculo {
    //@ public model instance nullable List<Veiculo> listaDeVeiculos;

    //@ public behavior
    //@ requires listaDeVeiculos != null;
    //@ requires listaDeVeiculos.size() >= 0;
    //@ requires listaDeVeiculos.size() < Integer.MAX_VALUE;
    //@ assignable listaDeVeiculos.objectState, java.io.FileWriter.estadoDosArquivos;
    //@ ensures listaDeVeiculos.size() == \old(listaDeVeiculos.size()) + 1;
    //@ ensures listaDeVeiculos.get(\old(listaDeVeiculos.size())) == veiculo;
    //@ signals_only Exception;
    public abstract void cadastrarVeiculo(Veiculo veiculo) throws Exception;

    //@ public normal_behavior
    //@ requires listaDeVeiculos != null;
    //@ requires listaDeVeiculos.size() >= 0;
    //@ requires (\forall int i; 0 <= i < listaDeVeiculos.size(); listaDeVeiculos.get(i) != null);
    //@ assignable \nothing;
    //@ ensures \result != null ==> (\exists int i; 0 <= i < listaDeVeiculos.size(); listaDeVeiculos.get(i) == \result && \result.getPlaca() != null && \result.getPlaca().equalsIgnoreCase(placa));
    //@ ensures \result == null ==> (\forall int i; 0 <= i < listaDeVeiculos.size(); listaDeVeiculos.get(i).getPlaca() == null || !listaDeVeiculos.get(i).getPlaca().equalsIgnoreCase(placa));
    public abstract /*@ nullable @*/ Veiculo obterVeiculo(String placa);

    //@ public normal_behavior
    //@ requires listaDeVeiculos != null;
    //@ requires listaDeVeiculos.size() >= 0;
    //@ assignable \nothing;
    //@ ensures \fresh(\result);
    //@ ensures \result.size() == listaDeVeiculos.size();
    //@ ensures (\forall int i; 0 <= i < listaDeVeiculos.size(); \result.get(i) == listaDeVeiculos.get(i));
    public abstract List<Veiculo> listarVeiculos();

    //@ public behavior
    //@ assignable veiculo.placa, veiculo.tipo, veiculo.modelo, java.io.FileWriter.estadoDosArquivos;
    //@ ensures veiculo.getPlaca() == placa;
    //@ ensures veiculo.getTipo() == tipo;
    //@ ensures veiculo.getModelo() == modelo;
    //@ signals_only Exception;
    public abstract void atualizarVeiculo(Veiculo veiculo, String placa, String tipo, String modelo) throws Exception;

    //@ public behavior
    //@ requires listaDeVeiculos != null;
    //@ requires listaDeVeiculos.size() >= 0;
    //@ assignable listaDeVeiculos.objectState, java.io.FileWriter.estadoDosArquivos;
    //@ ensures listaDeVeiculos.size() <= \old(listaDeVeiculos.size());
    //@ signals_only Exception;
    public abstract void removerVeiculo(String placa) throws Exception;

}
