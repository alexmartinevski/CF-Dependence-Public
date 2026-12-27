module

public import P33Contract
public import CF.P33.Main
public import CF.P33.Response
public import CF.P33.Modulus

@[expose] public section

open scoped BigOperators

namespace P33Palomar

open P33Contract Finset IntermediateField


variable {M : ℕ} {p : ℕ → ℝ}

private theorem law_iff : Law M p ↔ CF.P33.Law M p := by
  constructor <;> intro h <;> exact ⟨h.nonneg, h.sum⟩

private theorem good_iff : Good M p ↔ CF.P33.Good M p := by
  constructor
  · intro h
    exact ⟨law_iff.mp h.law, h.pos, h.rational, h.unique, h.fields, h.degree, h.galois⟩
  · intro h
    exact ⟨law_iff.mpr h.law, h.pos, h.rational, h.unique, h.fields, h.degree, h.galois⟩

private theorem Hmin_eq (M : ℕ) : Hmin M = CF.P33.Hmin M := by
  have hs : {p | Good M p} = {p | CF.P33.Good M p} := Set.ext fun p => good_iff
  unfold Hmin CF.P33.Hmin
  rw [hs]
  rfl

private theorem pw_eq (w : ℕ → ℕ) (M : ℕ) : pw w M = CF.P33.pw w M := rfl
private theorem b_eq (M j : ℕ) : b M j = CF.P33.b M j := rfl
private theorem b_fun_eq (M : ℕ) : b M = CF.P33.b M := funext (b_eq M)
private theorem Lstep_eq (M : ℕ) : Lstep M = CF.P33.Lstep M := rfl
private theorem denom_eq (M : ℕ) (p : ℕ → ℝ) : denom M p = CF.P33.denom M p := rfl
private theorem Sb_eq (M : ℕ) : Sb M = CF.P33.Sb M := rfl
private theorem InClass_iff : InClass M p ↔ CF.P33.InClass M p := Iff.rfl
private theorem dD_eq (M : ℕ) (p d : ℕ → ℝ) : dD M p d = CF.P33.dD M p d := rfl
private theorem D_eq (M : ℕ) (p : ℕ → ℝ) : D M p = CF.P33.D M p := rfl
private theorem TV_eq (M : ℕ) (p q : ℕ → ℝ) : TV M p q = CF.P33.TV M p q := rfl
private theorem CM_eq (M : ℕ) : CM M = CF.P33.CM M := rfl
private theorem beta_eq (ε : ℝ) : beta ε = CF.P33.beta ε := rfl


theorem prescribed_degree (hM : 3 ≤ M) :
    (∀ z : ℕ → ℕ, Good M (pw (fun j => b M j + Lstep M * z j) M)) ∧
    M + 1 ≤ Hmin M ∧ Hmin M ≤ Sb M ∧
    IsLeast (Set.range fun z : ℕ → ℕ => denom M (pw (fun j => b M j + Lstep M * z j) M)) (Sb M) ∧
    (∀ z : ℕ → ℕ, denom M (pw (fun j => b M j + Lstep M * z j) M) = Sb M ↔
      ∀ j ≤ M, pw (fun j => b M j + Lstep M * z j) M j = pw (b M) M j) ∧
    Sb M ≤ 10 * M - 3 ∧
    (Sb M = 10 * M - 3 ↔ ∃ j, 1 ≤ j ∧ M = 2 ^ (2 * j + 1) - 1) := by
  rcases CF.P33.main_theorem hM with ⟨hg, hlo, hhi, hleast, heq, hb, hs⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    apply good_iff.mpr
    exact hg z
  · rw [Hmin_eq]
    exact hlo
  · rw [Hmin_eq, Sb_eq]
    exact hhi
  · simpa only [pw_eq, b_eq, b_fun_eq, Lstep_eq, denom_eq, Sb_eq] using hleast
  · intro z
    simpa only [pw_eq, b_eq, b_fun_eq, Lstep_eq, denom_eq, Sb_eq] using heq z
  · rw [Sb_eq]
    exact hb
  · rw [Sb_eq]
    exact hs

theorem derivative_generates (hM : 3 ≤ M) (hp : InClass M p) {d : ℕ → ℚ}
    (hd : ∃ j ≤ M, d j ≠ 0) (hs : ∑ j ∈ range (M + 1), d j = 0) :
    ℚ⟮dD M p fun j => (d j : ℝ)⟯ = ℚ⟮D M p⟯ := by
  simpa only [dD_eq, D_eq] using CF.P33.InClass.derivative_generates hM (InClass_iff.mp hp) hd hs

theorem modulus_simplex (hM : 1 ≤ M) {ε : ℝ} (hε : 0 ≤ ε) :
    IsGreatest {x | ∃ p q, Law M p ∧ Law M q ∧ TV M p q ≤ ε ∧ x = |D M p - D M q|}
      (CM M * beta ε) := by
  simpa only [law_iff, TV_eq, D_eq, CM_eq, beta_eq] using CF.P33.modulus_simplex hM hε

end P33Palomar
