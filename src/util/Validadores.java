package util;

public abstract class Validadores {

    // A faixa U+0000–U+0020 nas extremidades corresponde ao trim()
    /*@ public normal_behavior
      @   requires cpf != null;
      @   assignable \nothing;
      @   ensures \result == \old(cpf.matches(
      @       "[\\x00-\\x20]*+(?:[ .-]*+[0-9]){11}[ .-]*+[\\x00-\\x20]*+"));
      @*/
    public static boolean ValidaCpf(String cpf)
    {
        cpf = cpf.trim().replace(".", "").replace("-", "").replace(" ", "");
        return cpf.length() == 11 && cpf.matches("\\d{11}");
    }

    /*@ public normal_behavior
    @   requires contato != null;
    @   assignable \nothing;
    @   ensures \result == \old(contato.matches(
    @       "[\\x00-\\x20]*+(?:[ ()-]*+[0-9]){11}[ ()-]*+[\\x00-\\x20]*+"));
    @*/
    public static boolean ValidaContato(String contato)
    {
        //@ ghost String contatoOriginal = contato;
        contato = contato.trim().replace("(", "").replace(")", "").replace("-", "").replace(" ", "");
        //@ assert contato.matches("\\d{11}") == contatoOriginal.matches(
        //@     "[\\x00-\\x20]*+(?:[ ()-]*+[0-9]){11}[ ()-]*+[\\x00-\\x20]*+");
        return contato.length() == 11 && contato.matches("\\d{11}");
    }

    /*@ public normal_behavior
      @   requires placa != null;
      @   assignable \nothing;
      @   ensures \result == \old(temFormatoPlaca(placa));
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

    /*@ public normal_behavior
      @   requires placa != null;
      @   //-RAC@ ensures \result == placa.placaAposNormalizacao();
      @ public static model pure boolean temFormatoPlaca(String placa) {
      @     String placaNormalizada = placa.trim().replace("-", "").toUpperCase();
      @     return placaNormalizada.matches("[A-Z]{3}(?:[0-9]{4}|[0-9][A-Z][0-9]{2})");
      @ }
      @*/
}
