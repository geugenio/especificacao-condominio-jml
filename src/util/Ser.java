package util;

import java.io.File;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.ObjectInputStream;
import java.io.ObjectOutputStream;
import java.util.List;

import model.Acesso;
import model.Entrega;
import model.Reserva;
import model.Residente;
import model.Veiculo;
import model.Visitante;

public abstract class Ser {
    private static final File ARQUIVO_RESIDENTE = new File("obj/residente.ser");
    private static final File ARQUIVO_VISITANTE = new File("obj/visitante.ser");
    private static final File ARQUIVO_VEICULO = new File("obj/veiculo.ser");
    private static final File ARQUIVO_ACESSO = new File("obj/acesso.ser");
    private static final File ARQUIVO_RESERVA = new File("obj/reserva.ser");
    private static final File ARQUIVO_ENTREGA = new File("obj/entrega.ser");

    //@ private static invariant ARQUIVO_RESIDENTE != null && \typeof(ARQUIVO_RESIDENTE) == \type(File);
    //@ private static invariant ARQUIVO_VISITANTE != null && \typeof(ARQUIVO_VISITANTE) == \type(File);
    //@ private static invariant ARQUIVO_VEICULO != null && \typeof(ARQUIVO_VEICULO) == \type(File);
    //@ private static invariant ARQUIVO_ACESSO != null && \typeof(ARQUIVO_ACESSO) == \type(File);
    //@ private static invariant ARQUIVO_RESERVA != null && \typeof(ARQUIVO_RESERVA) == \type(File);
    //@ private static invariant ARQUIVO_ENTREGA != null && \typeof(ARQUIVO_ENTREGA) == \type(File);

    /*@ public behavior
      @   assignable java.io.FileWriter.estadoDosArquivos;
      @   signals_only Exception;
      @   signals (Exception e) e.getClass() == Exception.class;
      @*/
    public static void salvarResidente(/*@ nullable @*/ List<Residente> lista) throws Exception{
        try {
            ARQUIVO_RESIDENTE.getParentFile().mkdirs();

            ObjectOutputStream oos = new ObjectOutputStream(new FileOutputStream(ARQUIVO_RESIDENTE));
            oos.writeObject(lista);
            oos.close();

        } catch (Exception e) {
            throw new Exception("Não foi possível salvar o arquivo");
        }
    }

    /*@ public behavior
      @   assignable java.io.FileWriter.estadoDosArquivos;
      @   signals_only Exception;
      @   signals (Exception e) e.getClass() == Exception.class;
      @*/
    public static /*@ nullable @*/ List<Residente> lerResidentes() throws Exception{
        try {
            if (ARQUIVO_RESIDENTE.exists() && ARQUIVO_RESIDENTE.isFile()) {
                ObjectInputStream ois = new ObjectInputStream(new FileInputStream(ARQUIVO_RESIDENTE));

                /*@ nullable @*/ Object obj = ois.readObject();
                if (obj == null || obj instanceof List) {
                    return (List<Residente>) obj;
                } else {
                    throw new Exception("Arquivo inválido");
                }
            }else{
                throw new Exception("Arquivo inválido");
            }

        } catch (Exception e) {
            throw new Exception("Não foi possível ler o arquivo");
        }
    }

    /*@ public behavior
      @   assignable java.io.FileWriter.estadoDosArquivos;
      @   signals_only Exception;
      @   signals (Exception e) e.getClass() == Exception.class;
      @*/
    public static void salvarVisitante(/*@ nullable @*/ List<Visitante> lista) throws Exception{
        try {
            ARQUIVO_VISITANTE.getParentFile().mkdirs();

            ObjectOutputStream oos = new ObjectOutputStream(new FileOutputStream(ARQUIVO_VISITANTE));
            oos.writeObject(lista);
            oos.close();

        } catch (Exception e) {
            throw new Exception("Não foi possível salvar o arquivo");
        }
    }

    /*@ public behavior
      @   assignable java.io.FileWriter.estadoDosArquivos;
      @   signals_only Exception;
      @   signals (Exception e) e.getClass() == Exception.class;
      @*/
    public static /*@ nullable @*/ List<Visitante> lerVisitantes() throws Exception{
        try {
            if (ARQUIVO_VISITANTE.exists() && ARQUIVO_VISITANTE.isFile()) {
                ObjectInputStream ois = new ObjectInputStream(new FileInputStream(ARQUIVO_VISITANTE));

                /*@ nullable @*/ Object obj = ois.readObject();
                if (obj == null || obj instanceof List) {
                    return (List<Visitante>) obj;
                } else {
                    throw new Exception("Arquivo inválido");
                }
            }else{
                throw new Exception("Arquivo inválido");
            }

        } catch (Exception e) {
            throw new Exception("Não foi possível ler o arquivo");
        }
    }

    /*@ public behavior
      @   assignable java.io.FileWriter.estadoDosArquivos;
      @   signals_only Exception;
      @   signals (Exception e) e.getClass() == Exception.class;
      @*/
    public static void salvarVeiculo(/*@ nullable @*/ List<Veiculo> lista) throws Exception{
        try {
            ARQUIVO_VEICULO.getParentFile().mkdirs();

            ObjectOutputStream oos = new ObjectOutputStream(new FileOutputStream(ARQUIVO_VEICULO));
            oos.writeObject(lista);
            oos.close();

        } catch (Exception e) {
            throw new Exception("Não foi possível salvar o arquivo");
        }
    }

    /*@ public behavior
      @   assignable java.io.FileWriter.estadoDosArquivos;
      @   signals_only Exception;
      @   signals (Exception e) e.getClass() == Exception.class;
      @*/
    public static /*@ nullable @*/ List<Veiculo> lerVeiculos() throws Exception{
        try {
            if (ARQUIVO_VEICULO.exists() && ARQUIVO_VEICULO.isFile()) {
                ObjectInputStream ois = new ObjectInputStream(new FileInputStream(ARQUIVO_VEICULO));

                /*@ nullable @*/ Object obj = ois.readObject();
                if (obj == null || obj instanceof List) {
                    return (List<Veiculo>) obj;
                } else {
                    throw new Exception("Arquivo inválido");
                }
            }else{
                throw new Exception("Arquivo inválido");
            }

        } catch (Exception e) {
            throw new Exception("Não foi possível ler o arquivo");
        }
    }

    /*@ public behavior
      @   assignable java.io.FileWriter.estadoDosArquivos;
      @   signals_only Exception;
      @   signals (Exception e) e.getClass() == Exception.class;
      @*/
    public static void salvarAcesso(/*@ nullable @*/ List<Acesso> lista) throws Exception{
        try {
            ARQUIVO_ACESSO.getParentFile().mkdirs();

            ObjectOutputStream oos = new ObjectOutputStream(new FileOutputStream(ARQUIVO_ACESSO));
            oos.writeObject(lista);
            oos.close();

        } catch (Exception e) {
            throw new Exception("Não foi possível salvar o arquivo");
        }
    }

    /*@ public behavior
      @   assignable java.io.FileWriter.estadoDosArquivos;
      @   signals_only Exception;
      @   signals (Exception e) e.getClass() == Exception.class;
      @*/
    public static /*@ nullable @*/ List<Acesso> lerAcessos() throws Exception{
        try {
            if (ARQUIVO_ACESSO.exists() && ARQUIVO_ACESSO.isFile()) {
                ObjectInputStream ois = new ObjectInputStream(new FileInputStream(ARQUIVO_ACESSO));

                /*@ nullable @*/ Object obj = ois.readObject();
                if (obj == null || obj instanceof List) {
                    return (List<Acesso>) obj;
                } else {
                    throw new Exception("Arquivo inválido");
                }
            }else{
                throw new Exception("Arquivo inválido");
            }

        } catch (Exception e) {
            throw new Exception("Não foi possível ler o arquivo");
        }
    }

    /*@ public behavior
      @   assignable java.io.FileWriter.estadoDosArquivos;
      @   signals_only Exception;
      @   signals (Exception e) e.getClass() == Exception.class;
      @*/
    public static void salvarReserva(/*@ nullable @*/ List<Reserva> lista) throws Exception{
        try {
            ARQUIVO_RESERVA.getParentFile().mkdirs();

            ObjectOutputStream oos = new ObjectOutputStream(new FileOutputStream(ARQUIVO_RESERVA));
            oos.writeObject(lista);
            oos.close();

        } catch (Exception e) {
            throw new Exception("Não foi possível salvar o arquivo");
        }
    }

    /*@ public behavior
      @   assignable java.io.FileWriter.estadoDosArquivos;
      @   signals_only Exception;
      @   signals (Exception e) e.getClass() == Exception.class;
      @*/
    public static /*@ nullable @*/ List<Reserva> lerReservas() throws Exception{
        try {
            if (ARQUIVO_RESERVA.exists() && ARQUIVO_RESERVA.isFile()) {
                ObjectInputStream ois = new ObjectInputStream(new FileInputStream(ARQUIVO_RESERVA));

                /*@ nullable @*/ Object obj = ois.readObject();
                if (obj == null || obj instanceof List) {
                    return (List<Reserva>) obj;
                } else {
                    throw new Exception("Arquivo inválido");
                }
            }else{
                throw new Exception("Arquivo inválido");
            }

        } catch (Exception e) {
            throw new Exception("Não foi possível ler o arquivo");
        }
    }

    /*@ public behavior
      @   assignable java.io.FileWriter.estadoDosArquivos;
      @   signals_only Exception;
      @   signals (Exception e) e.getClass() == Exception.class;
      @*/
    public static void salvarEntrega(/*@ nullable @*/ List<Entrega> lista) throws Exception{
        try {
            ARQUIVO_ENTREGA.getParentFile().mkdirs();

            ObjectOutputStream oos = new ObjectOutputStream(new FileOutputStream(ARQUIVO_ENTREGA));
            oos.writeObject(lista);
            oos.close();

        } catch (Exception e) {
            throw new Exception("Não foi possível salvar o arquivo");
        }
    }

    /*@ public behavior
      @   assignable java.io.FileWriter.estadoDosArquivos;
      @   signals_only Exception;
      @   signals (Exception e) e.getClass() == Exception.class;
      @*/
    public static /*@ nullable @*/ List<Entrega> lerEntregas() throws Exception{
        try {
            if (ARQUIVO_ENTREGA.exists() && ARQUIVO_ENTREGA.isFile()) {
                ObjectInputStream ois = new ObjectInputStream(new FileInputStream(ARQUIVO_ENTREGA));

                /*@ nullable @*/ Object obj = ois.readObject();
                if (obj == null || obj instanceof List) {
                    return (List<Entrega>) obj;
                } else {
                    throw new Exception("Arquivo inválido");
                }
            }else{
                throw new Exception("Arquivo inválido");
            }

        } catch (Exception e) {
            throw new Exception("Não foi possível ler o arquivo");
        }
    }
}
