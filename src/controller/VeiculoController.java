package controller;

import java.util.ArrayList;
import java.util.List;

import controller.interfaces.IVeiculo;
import model.Veiculo;
import util.Log;
import util.Ser;

public class VeiculoController implements IVeiculo{
    private /*@ spec_public nullable @*/ List<Veiculo> veiculos;
    //@ in listaDeVeiculos;
    //@ public represents listaDeVeiculos = veiculos;

    //@ public normal_behavior
    //@ assignable java.io.FileWriter.estadoDosArquivos, System.err.outputText;
    public VeiculoController(List<Veiculo> veiculos) {
        this.veiculos = veiculos;

        try {
            carregarDados();
        } catch (Exception e) {
            System.err.println("ERRO AO CARREGAR DADOS DE VEICULOS");
        }
    }

 public void cadastrarVeiculo(Veiculo veiculo) throws Exception {
        veiculos.add(veiculo);

        Log.gravar("Veiculo registrado para o modelo " + veiculo.getModelo() + " e placa: " + veiculo.getPlaca());
        salvarDados();
    }

    public /*@ nullable @*/ Veiculo obterVeiculo(String placa) {
        int tamanho = this.veiculos.size();
        //@ maintaining 0 <= i && i <= tamanho;
        //@ maintaining (\forall int k; 0 <= k < i; this.veiculos.get(k).getPlaca() == null || !this.veiculos.get(k).getPlaca().equalsIgnoreCase(placa));
        //@ loop_writes i;
        //@ decreases tamanho - i;
        for (int i = 0; i < tamanho; i++) {
            Veiculo v = this.veiculos.get(i);
            /*@ nullable @*/ String placaAtual = v.getPlaca();
            if (placaAtual != null && placaAtual.equalsIgnoreCase(placa)) {
                return v;
            }
        }
        return null;
    }

    public List<Veiculo> listarVeiculos() {
        return new ArrayList<>(veiculos);
    }

    public void atualizarVeiculo(Veiculo veiculo, String placa, String tipo, String modelo) throws Exception {
        veiculo.setPlaca(placa);
        veiculo.setTipo(tipo);
        veiculo.setModelo(modelo);

        Log.gravar("Atualização do veiculo de placa" + veiculo.getPlaca());
        salvarDados();
    }

    public void removerVeiculo(String placa) throws Exception {
        List<Veiculo> lista = this.veiculos;
        int tamanhoInicial = lista.size();
        int i = 0;
        //@ maintaining 0 <= i && i <= lista.size();
        //@ maintaining lista.size() <= tamanhoInicial;
        //@ loop_writes i, lista.objectState;
        //@ decreases lista.size() - i;
        while (i < lista.size()) {
            /*@ nullable @*/ Veiculo v = lista.get(i);
            /*@ nullable @*/ String placaAtual = (v != null) ? v.getPlaca() : null;
            if (placaAtual != null && placaAtual.equals(placa)) {
                lista.remove(i);
            } else {
                i++;
            }
        }

        Log.gravar("Remoção do veiculo de placa " + placa);
        salvarDados();
    }

    //@ public behavior
    //@ assignable java.io.FileWriter.estadoDosArquivos;
    //@ signals_only Exception;
    //@ signals (Exception e) e.getClass() == Exception.class;
    public void salvarDados() throws Exception {
        Ser.salvarVeiculo(veiculos);
    }

    //@ private behavior
    //@ assignable veiculos, java.io.FileWriter.estadoDosArquivos;
    //@ signals_only Exception;
    //@ signals (Exception e) e.getClass() == Exception.class;
    private void carregarDados() throws Exception {
        veiculos = Ser.lerVeiculos();
    }
}
