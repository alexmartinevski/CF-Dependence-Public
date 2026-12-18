import CF.P01.GammaDistanceDefs
import Mathlib.Topology.Order.Compact

/-!
# P01 A15: an unattained continuous endpoint forces escape from compact sets

The compact-gap argument is retained for arbitrary continuous real functions,
arbitrary unattained upper values and arbitrary filters.
-/

open Set Filter
open scoped Topology

namespace CF.P01.GammaDistance

theorem abs_tendsto_atTop_of_tendsto_unattained
    {f : ℝ → ℝ} {c : ℝ} (hf : Continuous f) (hlt : ∀ t, f t < c)
    {ι : Type*} {l : Filter ι} {u : ι → ℝ}
    (hlim : Tendsto (fun i => f (u i)) l (𝓝 c)) :
    Tendsto (fun i => |u i|) l atTop := by
  apply tendsto_atTop.2
  intro R
  by_cases hR : R ≤ 0
  · exact Eventually.of_forall fun i => hR.trans (abs_nonneg (u i))
  · have hRpos : 0 < R := lt_of_not_ge hR
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (show (Icc (-R) R).Nonempty from
        ⟨0, neg_nonpos.mpr hRpos.le, hRpos.le⟩) hf.continuousOn
    have he : ∀ᶠ i in l, f t < f (u i) := hlim.eventually (Ioi_mem_nhds (hlt t))
    filter_upwards [he] with i hi
    by_contra hn
    have hu := abs_lt.mp (lt_of_not_ge hn)
    exact not_lt_of_ge (hmax ⟨hu.1.le, hu.2.le⟩) hi

theorem sSup_range_eq_of_limit {f : ℝ → ℝ} {c : ℝ}
    (hle : ∀ t, f t ≤ c) (hlim : Tendsto f atTop (𝓝 c)) :
    sSup (Set.range f) = c := by
  have hb : BddAbove (Set.range f) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hle t
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty f)
    rintro _ ⟨t, rfl⟩
    exact hle t
  · exact le_of_tendsto hlim
      (Eventually.of_forall fun t => le_csSup hb (Set.mem_range_self t))

theorem sSup_range_eq_of_attained {f : ℝ → ℝ} {c : ℝ}
    (hle : ∀ t, f t ≤ c) {t : ℝ} (ht : f t = c) :
    sSup (Set.range f) = c := by
  have hb : BddAbove (Set.range f) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact hle u
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty f)
    rintro _ ⟨u, rfl⟩
    exact hle u
  · rw [← ht]
    exact le_csSup hb (Set.mem_range_self t)

end CF.P01.GammaDistance
