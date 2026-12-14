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
- Review: no person has reviewed the proofs yet. Sub-agents that did not write the formalization
  reviewed every statement and finding against the sources, once in each round; the main agent
  rechecked against the sources the findings of the agents that read them (the quotes behind E1 to
  E3, CASTER's Fig. 1D, which it read, with its counterexample recomputed, the pages of CASTER's
  supplementary material behind C1, the numbers of C2, and a sample of the citations of the
  literature section).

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

## Second round (2026-12-06)

The maintainer approved publishing the repository and two open questions found during the first
round, and pointed to the formalization of CASTER in progress in the collection for CASTER's
Theorem 1. Meanwhile the repositories of wASTRAL, ASTRAL-II, ASTRAL-III, ASTRAL-Pro and
ASTRAL-multi had been published.

How it was made:

- Requirements: those five repositories were added. A comparison of every constant of the
  packages found three names declared twice: one of this repository's, dropped for lean4-astral-ii's
  identical statement; one shared by lean4-astral-ii and lean4-astral-multi, which
  lean4-astral-multi renamed; one shared by lean4-wastral and lean4-astral-iii, in modules that this
  repository does not import and that its audit leaves out.
- Proofs: sub-agents stated and proved, from those repositories, the results of wASTRAL, ASTRAL-II,
  ASTRAL-III, ASTRAL-Pro and ASTRAL-multi that the paper restates, the bridge of ASTRAL-Pro's score
  to the quartet score, and the theorem that the search returns the dominant tree; the main agent
  integrated them and added two statements to the Challenge.
- Audit: a sub-agent read CASTER's supplementary material, now in the collection's library of
  papers, and the main agent checked the pages it cites; C1 and the account of CASTER's proofs
  were revised. An independent sub-agent reviewed the new statements and C1, and its points were
  settled before the round's commit.

Figures, from the transcript of the session, from the maintainer's go (2026-12-06 08:41 CST) to
09:29 CST:

- elapsed time: 0.80 hours;
- sub-agents: 6, launched by the main session, at most 4 running at once, 1.2 hours of working
  time in all;
- sub-agents: 407 tool calls; tokens 0.49 M output, 1.55 M input, 69 M cache reads;
- main session: 215 tool calls; tokens 0.21 M output, 0.49 M input, 66 M cache reads;
- model calls: `claude-opus-5-5`, 214 from the main session and 385 from the sub-agents.

## Third round (2026-12-13)

lean4-caster had been published, with CASTER's Theorem 1 and the average over the multispecies
coalescent that it rests on. The maintainer asked to finish the formalization.

How it was made:

- Requirements: lean4-caster was added, its build hard-linked from the local checkout, after a
  comparison of every constant of the packages found no name that it shares with another.
- Proofs: a sub-agent restated, from lean4-caster, CASTER's Theorem 1 and Proposition 1, its
  counting formulas and the parameters of its models, proved ASTER's claims on CASTER from them,
  relabelled this repository's own CASTER results with lean4-caster's labels, and bridged the two
  representations of CASTER's weights and transition probabilities; the main agent integrated them
  and revised the documents.

Figures, from the transcript of the session, from the maintainer's request (2026-12-13 19:04
UTC-8) to 19:33:

- elapsed time: 0.47 hours;
- sub-agents: 1, 0.4 hours of working time, 113 tool calls; tokens 0.15 M output, 0.39 M input,
  28 M cache reads;
- main session: 39 tool calls; tokens 0.04 M output, 0.60 M input, 23 M cache reads;
- model calls: `claude-opus-5-5`, 41 from the main session and 109 from the sub-agent, in Claude
  Code 2.1.346.

