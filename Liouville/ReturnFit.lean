import Liouville.TileTransfer
namespace Liouville.Fit
open Filter Residues OrbitPredictor
noncomputable section
variable {X : ℕ → ℕ} {T : ℕ → ℕ → Set Row} {m : ℕ}

theorem score_rev (x : ℕ) (f g h : Row) :
    score x (f-g) h = score x (g-f) h := by
  change |pair x (x^2) (f-g) h| = |pair x (x^2) (g-f) h|
  rw [pair_sub,pair_sub,abs_sub_comm]

theorem Scheme.joint_fit (S : Scheme X T m) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ c η N, ∀ᶠ n in atTop, ∀ w : Row, (∀ t, |w t| ≤ 1) →
      ∃ f, Reach (insert w (T c n)) η N f ∧
        score (X n) (sign-f) w < δ ∧ (S.tiles n).total (f-sign) ≤ ε := by
  obtain ⟨c,e,hp,hc⟩ := S.bounded (by norm_num : (0:ℝ) < 2) he
  let η := min δ e
  have hη : 0 < η := lt_min hd hp
  obtain ⟨N,hN⟩ := exists_nat_gt (1/η^2)
  refine ⟨c,η,N,?_⟩
  filter_upwards [hc] with n hn
  intro w hw
  have hx : 0 < mass (X n) (X n ^ 2) := by linarith [harm_lower (S.large n)]
  have ht : ∀ g ∈ insert w (T c n), ∀ t, |g t| ≤ 1 := by
    rintro g (rfl|hg)
    · exact hw
    exact S.unit c n g hg
  obtain ⟨f,hf,_,hs⟩ := fit hx (fun t => (sign_abs t).le) ht hη
    ((div_lt_iff₀ (by positivity : 0 < η^2)).mp hN)
  refine ⟨f,hf,(hs w (Set.mem_insert _ _)).trans_le (min_le_left _ _),hn _ ?_ ?_⟩
  · intro t
    change |f t - sign t| ≤ 2
    linarith [abs_sub (f t) (sign t),hf.bound t,sign_abs t]
  intro g hg
  rw [score_rev]
  exact (hs g (Set.mem_insert_of_mem _ hg)).trans_le (min_le_right _ _)

end
end Liouville.Fit
