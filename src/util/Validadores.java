package util;

public abstract class Validadores {

    /*@ public normal_behavior
      @   requires cpf != null;
      @   assignable \nothing;
      @   ensures \result == (
      @       \old(cpf).trim().replace(".", "").replace("-", "").replace(" ", "").length() == 11
      @       && \old(cpf).trim().replace(".", "").replace("-", "").replace(" ", "").matches("\\d{11}"));
      @*/
    public static boolean ValidaCpf(String cpf)
    {
        cpf = cpf.trim().replace(".", "").replace("-", "").replace(" ", "");
        return cpf.length() == 11 && cpf.matches("\\d{11}");
    }

    /*@ public normal_behavior
      @   requires contato != null;
      @   assignable \nothing;
      @   ensures \result == (
      @       \old(contato).trim().replace("(", "").replace(")", "").replace("-", "").replace(" ", "").length() == 11
      @       && \old(contato).trim().replace("(", "").replace(")", "").replace("-", "").replace(" ", "").matches("\\d{11}"));
      @*/
    public static boolean ValidaContato(String contato)
    {
        contato = contato.trim().replace("(", "").replace(")", "").replace("-", "").replace(" ", "");
        return contato.length() == 11 && contato.matches("\\d{11}");
    }

    /*@ public normal_behavior
      @   requires placa != null;
      @   assignable \nothing;
      @   ensures \result == (
      @       \old(placa).trim().replace("-", "").toUpperCase().matches("^[A-Z]{3}[0-9]{4}$")
      @       || \old(placa).trim().replace("-", "").toUpperCase().matches("^[A-Z]{3}[0-9][A-Z][0-9]{2}$"));
      @*/
    public static boolean ValidaPlaca(String placa)
    {
        placa = placa.trim().replace("-", "").toUpperCase();

        // Expressões regulares para os dois formatos de placas
        String regexAntigo = "^[A-Z]{3}[0-9]{4}$";       // Formato antigo
        String regexMercosul = "^[A-Z]{3}[0-9][A-Z][0-9]{2}$"; // Formato Mercosul

        // Verifica se a placa corresponde a algum dos formatos
        return placa.matches(regexAntigo) || placa.matches(regexMercosul);
    }
}
