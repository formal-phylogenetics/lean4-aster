# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of ASTER while other
  sessions formalized the other papers of the ASTRAL family, and for every claim to be formalized.
- Formalization: Claude Opus 5.5 (`claude-opus-5-5`), in Claude Code 2.1.337 (VS Code extension,
  Claude Agent SDK), in one session: a main agent and sub-agents of the same model.
- Procedure: the skill formalize-math-paper, version 4.8.1
  (<https://github.com/vltanh/formalize-math-paper>), with the conventions of the collection rooted
  at lean4-phylogenetics.
- Review: no person has reviewed the proofs yet. A sub-agent that did not write the formalization
  reviewed every statement and finding against the sources; the main agent rechecked against the
  sources the findings of the agents that read them (the quotes behind E1 to E3, CASTER's Fig. 1D,
  which it read, with its counterexample recomputed, the numbers of C2, and a sample of the
  citations of the literature section).

## First formalization (2026-12-05)

How it was made:

- Setup: the repository was started from the collection's templates; lean4-astral and the network
  hub's library were added as requirements, their builds hard-linked from local checkouts.
- Reading: three sub-agents read the cited sources (CASTER and its supplementary material, which
  could not be obtained; Solís-Lemus, Yang, Ané 2016 and the network coalescent of
  lean4-phylogenetics; ASTRAL-Pro, ASTRAL-Pro 2, ASTRAL-multi, ASTRAL-III and wASTRAL), and a fourth
  searched the literature.
- Statements: the main agent wrote every statement before its proof, module by module, and the
  Challenge.
- Proofs: the main agent proved the framework, ASTRAL's and CASTER's places in it, the search and
  the discussion; sub-agents proved one module each (the dynamic program, placement, NNI moves, the
  network of Solís-Lemus, Yang, Ané, CASTER's site weights, models and pair weights) and wrote the
  Challenge's bridge and Solution, each checking only its own file.
- Audit: the main agent wrote the report and rechecked the findings against the sources; an
  independent sub-agent reviewed the statements and the findings, and its points were settled
  before the report was completed.

Figures, from the transcript of the session, from its start (2026-12-05 22:55 CST, UTC-6) to the
commit that completes the report (2026-12-06 00:35 CST):

- elapsed time: 1.66 hours;
- sub-agents: 16 (15 launched by the main session), at most 5 running at once, 3.8 hours of working
  time in all;
- sub-agents: 905 tool calls; tokens 1.28 M output, 3.54 M input, 132 M cache reads;
- main session: 309 tool calls; tokens 0.45 M output, 0.86 M input, 158 M cache reads;
- model calls: `claude-opus-5-5`, 296 from the main session and 850 from the sub-agents.

The figures leave out the work of the other sessions of the ASTRAL family, whose repositories this
one requires or will require, and the work of the sessions that wrote lean4-astral,
lean4-allman2011 and lean4-phylogenetics.
