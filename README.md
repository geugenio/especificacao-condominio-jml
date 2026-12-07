# Sobre o projeto
Este repositório foi desenvolvido para a disciplina de Lógica Aplicada À Engenharia de Software com foco em Especificação Formal com **JML (Java Modeling Language).**
- **Projeto base:** código original de domínio e interface foi obtido a partir do projeto acadêmico de https://github.com/eduardaperez/gerenciamento_condominio
- **Objetivo do trabalho:** Análise de integridade, identificação de inconsistências e especificação de contratos formais de software sobre o sistema existente.

## Verificação do projeto com OpenJML

Com o OpenJML disponível no `PATH`, execute o comando abaixo no PowerShell a partir da raiz do projeto.

```powershell
openjml --esc --progress --timeout-method=10 --specs-path specs -sourcepath src .\src\*.java
```

O comando inicia a verificação estática em `App.java` e carrega as classes referenciadas a partir de `src`, incluindo as `views`. O OpenJML usa as especificações de `specs/`, mostra o progresso e limita a 10 segundos o tempo do solver por método.
