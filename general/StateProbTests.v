From General Require Export StateProbReport.
From Examples Require Import FlipIncrWhileTrue.

(* T2: flip_while_true p is equivalent to put 0; geom p 0, by a derivation *)
Theorem T2 (p : Bounded 0 1) :
pequiv (S := nat) (fflip_incr_while_true p) (ffput 0;; geom p 0).
Proof.
eapply pequiv_trans; [exact (report_sound (flip_incr_while_true_correct p)) | ].
apply pequiv_eq.
f_equal.
extensionality u.
apply ret_right.
Qed.
