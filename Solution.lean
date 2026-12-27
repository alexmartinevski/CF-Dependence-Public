module

public import CF.P33.Main
public import CF.P33.Response
public import CF.P33.Modulus

@[expose] public section

open scoped BigOperators

namespace P33Palomar

open CF.P33 Finset IntermediateField

variable {M : ℕ} {p : ℕ → ℝ}

theorem prescribed_degree (hM : 3 ≤ M) :
    (∀ z : ℕ → ℕ, Good M (pw (fun j => b M j + Lstep M * z j) M)) ∧
    M + 1 ≤ Hmin M ∧ Hmin M ≤ Sb M ∧
    IsLeast (Set.range fun z : ℕ → ℕ => denom M (pw (fun j => b M j + Lstep M * z j) M)) (Sb M) ∧
    (∀ z : ℕ → ℕ, denom M (pw (fun j => b M j + Lstep M * z j) M) = Sb M ↔
      ∀ j ≤ M, pw (fun j => b M j + Lstep M * z j) M j = pw (b M) M j) ∧
    Sb M ≤ 10 * M - 3 ∧
    (Sb M = 10 * M - 3 ↔ ∃ j, 1 ≤ j ∧ M = 2 ^ (2 * j + 1) - 1) := by
  exact CF.P33.main_theorem hM

theorem derivative_generates (hM : 3 ≤ M) (hp : InClass M p) {d : ℕ → ℚ}
    (hd : ∃ j ≤ M, d j ≠ 0) (hs : ∑ j ∈ range (M + 1), d j = 0) :
    ℚ⟮dD M p fun j => (d j : ℝ)⟯ = ℚ⟮D M p⟯ := by
  exact CF.P33.InClass.derivative_generates hM hp hd hs

theorem modulus_simplex (hM : 1 ≤ M) {ε : ℝ} (hε : 0 ≤ ε) :
    IsGreatest {x | ∃ p q, Law M p ∧ Law M q ∧ TV M p q ≤ ε ∧ x = |D M p - D M q|}
      (CM M * beta ε) := by
  exact CF.P33.modulus_simplex hM hε

end P33Palomar
