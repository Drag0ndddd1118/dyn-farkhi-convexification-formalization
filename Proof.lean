import DynFarkhi

theorem verify_dyn_farkhi_target :
    ¬ (∀ n : ℕ, 0 < n →
        ∀ A B : Set (EuclideanSpace ℝ (Fin n)),
          A.Nonempty → IsCompact A → B.Nonempty → IsCompact B →
            DynFarkhiSpec.convexityDefect (Set.image2 (· + ·) A B) ^ 2 ≤
              DynFarkhiSpec.convexityDefect A ^ 2 + DynFarkhiSpec.convexityDefect B ^ 2) :=
  DynFarkhi.dyn_farkhi_disproved

#print axioms DynFarkhi.dyn_farkhi_disproved
#print axioms DynFarkhi.symmetric_dyn_farkhi_counterexample_dim3
