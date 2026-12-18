-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointStatement
public import TiltedIsing.Impl.Sos.SmallLocalityPlanarFinite

/-! # Canonical quotient embeddings of fixed marked windows

The proof of Lemma 6.15 [`lem:physical-reconstruction`] and the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]; the interpretation of embedding.
The quotient is injective on the whole radius-two neighbourhood. The
threshold depends on the specified finite patch, and is eventually met
along every admissible winding sequence with positive first slope.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

private theorem small_multiple (m : ℕ+) (R : ℕ) (hm : 2 * R < (m : ℕ))
    (u v a : ℤ) (hu : -(R : ℤ) ≤ u ∧ u ≤ R) (hv : -(R : ℤ) ≤ v ∧ v ≤ R)
    (he : u - v = a * (m : ℕ)) : a = 0 := by
  have hm' : 2 * (R : ℤ) < (m : ℕ) := by exact_mod_cast hm
  by_contra hn
  rcases lt_or_gt_of_ne hn with ha | ha
  · have ha' : a ≤ -1 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -a - 1 by omega) (show (0 : ℤ) ≤ (m : ℕ) by omega)]
  · have ha' : 1 ≤ a := by omega
    nlinarith [mul_nonneg (show 0 ≤ a - 1 by omega) (show (0 : ℤ) ≤ (m : ℕ) by omega)]

/-- The transverse quotient embeds any square box once both periods
that can generate a short transverse vector exceed its width. The
second winding is unrestricted. -/
theorem hmsosTransverseBox_injective (n Θ₁ Θ₂ : ℕ+) (R : ℕ)
    (hn : 2 * R < (n : ℕ)) (hΘ₁ : 2 * R < (Θ₁ : ℕ)) :
    Set.InjOn (fun x : Square => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂))
      (Set.Icc (-(R : ℤ), -(R : ℤ)) (R, R)) := by
  intro x hx y hy hxy
  obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hxy
  have h₁ : x.1 - y.1 = p.2 * (n : ℕ) := by
    exact (congrArg Prod.fst hp).symm
  have hb := small_multiple n R hn x.1 y.1 p.2 ⟨hx.1.1, hx.2.1⟩ ⟨hy.1.1, hy.2.1⟩ h₁
  have h₂ : x.2 - y.2 = (-p.1) * (Θ₁ : ℕ) := by
    simpa only [transversePeriods_apply, Prod.snd_sub, hb, zero_mul, sub_zero, neg_mul] using
      (congrArg Prod.snd hp).symm
  have ha := small_multiple Θ₁ R hΘ₁ x.2 y.2 (-p.1)
    ⟨hx.1.2, hx.2.2⟩ ⟨hy.1.2, hy.2.2⟩ h₂
  rw [hb, zero_mul] at h₁
  rw [ha, zero_mul] at h₂
  exact Prod.ext (by omega) (by omega)

/-- Every finite transverse set has one period threshold for the exact
canonical quotient, uniformly over the second winding. -/
theorem hmsosFiniteWindow_embedding (B : Finset Square) :
    ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) → N ≤ (Θ₁ : ℕ) →
      Set.InjOn (fun x : Square => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂))
        (B : Set Square) := by
  let R := B.sup (fun x => max x.1.natAbs x.2.natAbs)
  have hbox : (B : Set Square) ⊆ Set.Icc (-(R : ℤ), -(R : ℤ)) (R, R) := by
    intro x hx
    have hR : max x.1.natAbs x.2.natAbs ≤ R := Finset.le_sup (f := fun x => max x.1.natAbs x.2.natAbs) hx
    have h₁ : |x.1| ≤ (R : ℤ) := by
      have h : (x.1.natAbs : ℤ) ≤ R := by exact_mod_cast (le_trans (le_max_left _ _) hR)
      simpa only [Int.natCast_natAbs] using h
    have h₂ : |x.2| ≤ (R : ℤ) := by
      have h : (x.2.natAbs : ℤ) ≤ R := by exact_mod_cast (le_trans (le_max_right _ _) hR)
      simpa only [Int.natCast_natAbs] using h
    exact ⟨⟨(abs_le.mp h₁).1, (abs_le.mp h₂).1⟩,
      ⟨(abs_le.mp h₁).2, (abs_le.mp h₂).2⟩⟩
  refine ⟨2 * R + 1, fun n Θ₁ Θ₂ hn hΘ₁ => ?_⟩
  exact (hmsosTransverseBox_injective n Θ₁ Θ₂ R (by omega) (by omega)).mono hbox

/-- The full neighbourhood of a fixed complete marked patch embeds;
there is no restriction on its sorting heights. -/
theorem hmsosFiniteWindow_neighbourhood_embedding (B : Finset Square) :
    ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) → N ≤ (Θ₁ : ℕ) →
      Set.InjOn (fun x : Square => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂))
        (nbhd2 (B : Set Square)) := by
  have hfin := sosSmallLocality_nbhd2_finite (B : Set Square) B.finite_toSet
  obtain ⟨N, hN⟩ := hmsosFiniteWindow_embedding hfin.toFinset
  refine ⟨N, fun n Θ₁ Θ₂ hn hΘ₁ => ?_⟩
  simpa only [Set.Finite.coe_toFinset] using hN n Θ₁ Θ₂ hn hΘ₁

/-- A positive limiting first slope forces the first winding to infinity,
so the fixed-patch embedding threshold is reached in the source regime. -/
theorem hmsosWindings_first_tendsto_atTop (n Θ₁ Θ₂ : ℕ → ℕ+) (θ₁ θ₂ : ℝ)
    (hθ₁ : 0 < θ₁) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂) :
    Tendsto (fun k => (Θ₁ k : ℕ)) atTop atTop := by
  have hn : Tendsto (fun k => ((n k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hw.1
  have hprod := hn.atTop_mul_pos hθ₁ hw.2.1
  have he : (fun k => ((n k : ℕ) : ℝ) * (((Θ₁ k : ℕ) : ℝ) / (n k : ℕ))) =
      fun k => ((Θ₁ k : ℕ) : ℝ) := by
    funext k
    have hne : ((n k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (n k).ne_zero
    field_simp
  rw [he] at hprod
  exact tendsto_natCast_atTop_iff.mp hprod

/-- Every fixed patch, together with its constraint neighbourhood, embeds
eventually along every admissible sequence. -/
theorem hmsosPhysicalLocalLimit_windowEmbedding_eventually
    (B : Finset Square) (n Θ₁ Θ₂ : ℕ → ℕ+) (θ₁ θ₂ : ℝ)
    (hθ₁ : 0 < θ₁) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂) :
    ∀ᶠ k in atTop, Set.InjOn
      (fun x : Square => (QuotientAddGroup.mk x : TransverseTorus (n k) (Θ₁ k) (Θ₂ k)))
      (nbhd2 (B : Set Square)) := by
  obtain ⟨N, hN⟩ := hmsosFiniteWindow_neighbourhood_embedding B
  filter_upwards [hw.1.eventually_ge_atTop N,
    (hmsosWindings_first_tendsto_atTop n Θ₁ Θ₂ θ₁ θ₂ hθ₁ hw).eventually_ge_atTop N] with k hn hΘ₁
  exact hN _ _ _ hn hΘ₁

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction statements

These declarations are geometric or law-transport construction helpers
for the proof of Lemma 6.15 [`lem:physical-reconstruction`]; the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. They do not
register `#apply-reconstruction`, the physical-local-limit parent, or
the physical-GFF transfer parent.

* Reference, matching and family parameters range over their whole
  displayed carriers. The families retain full finite supports and
  changed-cube sets, including every sorting height.
* Every displayed finite window, coordinate, integer shift and period is
  universally quantified in the order printed in its header. A fixed
  patch embedding threshold is chosen after that patch and before all
  sufficiently large periods. This is not a uniform defect-size cutoff.
* `hshift` and `ht` express actual common-lift or tiling identities.
  Their use on canonical realizations is discharged by the proved
  rigidity and raw-matching identities. They are helper comparison
  conditions, not new premises of a source parent theorem.
* `hmono` is the actual fiber's retained physical monotonicity;
  `hsheet` is the exact faithful observation-sheet predicate.
  `hinj`, `hcover`, `href`, `hq`, `hdots`, and `hcolumns`, when present,
  are the explicitly displayed geometric or finite certificate
  conditions. The stronger embedded-window theorem discharges query
  sheet membership from canonical quotient injectivity.
* `hvalid` and `hmarg`, when present, are the support conclusion of the
  exact joint statement and the proved reference-marginal equality. No
  auxiliary stationary physical coupling is assumed.
* `hw` is precisely the actual admissible winding regime. Its positive
  first limiting slope gives divergence of the first winding; the
  second winding is unrestricted in the fixed-window injection bound.
* Each final proposition below is the exact proved conclusion: whole
  law equality, simultaneous family/observation transport, clopen cover,
  actual embedded list/spin/height agreement, or eventual canonical
  quotient injectivity, as indicated by its docstring.

### `hmsosTransverseBox_injective`

```lean
theorem hmsosTransverseBox_injective (n Θ₁ Θ₂ : ℕ+) (R : ℕ)
    (hn : 2 * R < (n : ℕ)) (hΘ₁ : 2 * R < (Θ₁ : ℕ)) :
    Set.InjOn (fun x : Square => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂))
      (Set.Icc (-(R : ℤ), -(R : ℤ)) (R, R))
```

### `hmsosFiniteWindow_embedding`

```lean
theorem hmsosFiniteWindow_embedding (B : Finset Square) :
    ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) → N ≤ (Θ₁ : ℕ) →
      Set.InjOn (fun x : Square => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂))
        (B : Set Square)
```

### `hmsosFiniteWindow_neighbourhood_embedding`

```lean
theorem hmsosFiniteWindow_neighbourhood_embedding (B : Finset Square) :
    ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) → N ≤ (Θ₁ : ℕ) →
      Set.InjOn (fun x : Square => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂))
        (nbhd2 (B : Set Square))
```

### `hmsosWindings_first_tendsto_atTop`

```lean
theorem hmsosWindings_first_tendsto_atTop (n Θ₁ Θ₂ : ℕ → ℕ+) (θ₁ θ₂ : ℝ)
    (hθ₁ : 0 < θ₁) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂) :
    Tendsto (fun k => (Θ₁ k : ℕ)) atTop atTop
```

### `hmsosPhysicalLocalLimit_windowEmbedding_eventually`

```lean
theorem hmsosPhysicalLocalLimit_windowEmbedding_eventually
    (B : Finset Square) (n Θ₁ Θ₂ : ℕ → ℕ+) (θ₁ θ₂ : ℝ)
    (hθ₁ : 0 < θ₁) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂) :
    ∀ᶠ k in atTop, Set.InjOn
      (fun x : Square => (QuotientAddGroup.mk x : TransverseTorus (n k) (Θ₁ k) (Θ₂ k)))
      (nbhd2 (B : Set Square))
```
-/
