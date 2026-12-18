-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedPlaneTrim
public import TiltedIsing.Impl.Reference.PlaneLabelMassPlane
public import TiltedIsing.Impl.Reference.PlaneMassMoments
public import TiltedIsing.Impl.Reference.PositionPlaneTrimFamily
import Mathlib.Tactic

/-! # Size and moment data of a one-source plane family

Generic consequences, for a label family of rows with one source slot (`m = 1`), of a finite plane
family mass at positive spatial exponent:

* `markedFamilyMass_firstMoments`: each row has a finite first moment of the displacement of a
  fermion slot from the source slot;
* `planeLabelSizeData_markedPush`: the fermion restrictions (`markedPush`) of the rows have the
  plane size data (`PlaneLabelSizeData`);
* `markedFamilyMass_half_le`: halving the engineering scale costs at most the factor two;
* `planeLabelSizeData_markedTrimRows`: the fermion restrictions of the Taylor trimmed rows
  (`markedTrimRows`) have the plane size data, from the source mass at engineering scale `r / 2`
  and spatial scale `r`, via `nativePositionTrimFamily_plane_mass_le`.

The ordinary analogues are `planeLabelMomentData_of_planeFamilyMass`,
`planeLabelSizeData_of_planeMass` and `planeLabelTrim_hasSum_of_pretrimMasses`. -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- A finite one-source plane family mass at positive spatial exponent makes the scaled Steiner
integral of every row finite. -/
theorem markedFamilyMass_steiner_lt_top {I : Type*} (f : I → ℕ)
    (κ ρ s r : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (hmass : nativeJetPlaneFamilyMass (m := 1) f κ ρ s r dirs U ≠ ⊤) (l : I) :
    ∫⁻ x, referencePlanar_steinerWeight κ (fun i => r • x i) ∂(U l).variation < ⊤ := by
  have hterm :
      ENNReal.ofReal (ρ ^ f l * (Real.sqrt s) ^ f l *
        s ^ (ordinaryJetOrder (dirs l) + 1) / s ^ 2) *
        ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(U l).variation ≠ ⊤ :=
    ENNReal.ne_top_of_tsum_ne_top (by simpa [nativeJetPlaneFamilyMass] using hmass) l
  have hcoef : 0 < ρ ^ f l * (Real.sqrt s) ^ f l *
      s ^ (ordinaryJetOrder (dirs l) + 1) / s ^ 2 := by positivity
  by_contra hnot
  have htop : ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(U l).variation = ⊤ :=
    top_unique (le_of_not_gt hnot)
  apply hterm
  rw [htop]
  exact ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hcoef))

/-- **First moments of a one-source plane family.**  A finite plane family mass at positive spatial
exponent `κ ≥ 0` (and positive scale `r`) gives finite first moments of the displacement of every
fermion slot from the source slot. -/
theorem markedFamilyMass_firstMoments {I : Type*} (f : I → ℕ)
    (κ ρ s r : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hr : 0 < r)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (hmass : nativeJetPlaneFamilyMass (m := 1) f κ ρ s r dirs U ≠ ⊤) (l : I) (k : Fin (f l)) :
    Integrable (fun x : (Fin (f l) ⊕ Fin 1) → ℝ × ℝ => ‖x (.inl k) - x (Sum.inr 0)‖)
      (U l).variation := by
  have : Nonempty (Fin (f l) ⊕ Fin 1) := ⟨Sum.inr 0⟩
  exact integrable_pair_norm_of_scaledSteinerMass κ r hκ hr (U l)
    (markedFamilyMass_steiner_lt_top f κ ρ s r hρ hs dirs U hmass l) (.inl k) (Sum.inr 0)

/-- Halving the engineering scale at fixed spatial scale costs at most the factor two on the
one-source plane family mass (the degree weight is unchanged). -/
theorem markedFamilyMass_half_le {I : Type*} (f : I → ℕ) (κ ρ r : ℝ) (hρ : 0 ≤ ρ) (hr : 0 < r)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 1) → ℝ × ℝ) ℂ) :
    nativeJetPlaneFamilyMass (m := 1) f κ ρ (r / 2) r dirs U ≤
      2 * nativeJetPlaneFamilyMass (m := 1) f κ ρ r r dirs U := by
  unfold nativeJetPlaneFamilyMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  let n := f l
  let k := ordinaryJetOrder (dirs l)
  have hsq : (Real.sqrt (r / 2)) ^ n ≤ (Real.sqrt r) ^ n :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by linarith)) n
  have hCoeff : ρ ^ n * (Real.sqrt (r / 2)) ^ n * (r / 2) ^ (k + 1) / (r / 2) ^ 2 ≤
      2 * (ρ ^ n * (Real.sqrt r) ^ n * r ^ (k + 1) / r ^ 2) := by
    have h2 : (r / 2) ^ (k + 1) / (r / 2) ^ 2 ≤ 2 * (r ^ (k + 1) / r ^ 2) := by
      have hk : (r / 2) ^ k ≤ r ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      have h3 : (r / 2) ^ (k + 1) ≤ r ^ (k + 1) / 2 := by
        rw [pow_succ, pow_succ]
        nlinarith [hk, hr]
      have h4 : 2 * (r ^ (k + 1) / r ^ 2) * (r / 2) ^ 2 = r ^ (k + 1) / 2 := by
        field_simp
      rw [div_le_iff₀ (by positivity), h4]
      exact h3
    calc ρ ^ n * (Real.sqrt (r / 2)) ^ n * (r / 2) ^ (k + 1) / (r / 2) ^ 2
        = (ρ ^ n * (Real.sqrt (r / 2)) ^ n) * ((r / 2) ^ (k + 1) / (r / 2) ^ 2) := by ring
      _ ≤ (ρ ^ n * (Real.sqrt r) ^ n) * (2 * (r ^ (k + 1) / r ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) h2 (by positivity)
            (by positivity)
      _ = _ := by ring
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← mul_assoc,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hCoeff) le_rfl

/-- The fermion restriction of a one-source row has total variation at most that of the row. -/
theorem markedPush_variation_le {f : ℕ} (V : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) :
    (V.map (fermionRestrict f 1)).variation Set.univ ≤ V.variation Set.univ :=
  referencePlanar_variation_map_univ_le V (measurable_fermionRestrict f 1)

/-- **Size data of the fermion restrictions of a one-source plane family.**  A finite one-source
plane family mass at positive scale `s` gives the plane size data of the fermion restrictions of
the rows at every momentum radius `R` with `planeSlotConst D * R ≤ c * s`, `1 ≤ c` and
`c ^ 2 ≤ ρ`; the one-source analogue of `planeLabelSizeData_of_planeMass`. -/
theorem planeLabelSizeData_markedPush (D : AdaptedInfraredCutoffData) {I : Type*}
    (deg : I → ℕ) (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
    (V : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    {κ ρ s r c R : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hlen : ∀ ℓ x, (dirs ℓ x).length ≤ 2)
    (hmass : nativeJetPlaneFamilyMass (m := 1) deg κ ρ s r dirs V ≠ ⊤)
    (hR : 0 ≤ R) (hc : 1 ≤ c) (hRs : planeSlotConst D * R ≤ c * s) (hρc : c ^ 2 ≤ ρ) :
    PlaneLabelSizeData D deg dirs (fun ℓ => (V ℓ).map (fermionRestrict (deg ℓ) 1)) R := by
  classical
  have hterm (ℓ : I) : ENNReal.ofReal (ρ ^ deg ℓ * (Real.sqrt s) ^ deg ℓ *
        s ^ (ordinaryJetOrder (dirs ℓ) + 1) / s ^ 2) *
        ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(V ℓ).variation ≠ ⊤ :=
    ENNReal.ne_top_of_tsum_ne_top hmass ℓ
  have hconst (ℓ : I) : 0 < ρ ^ deg ℓ * (Real.sqrt s) ^ deg ℓ *
      s ^ (ordinaryJetOrder (dirs ℓ) + 1) / s ^ 2 := by positivity
  have hW (ℓ : I) : (∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(V ℓ).variation) ≠ ⊤ := by
    intro h
    apply hterm ℓ
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (hconst ℓ)).ne']
  have hvar (ℓ : I) : (V ℓ).variation Set.univ ≤
      ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(V ℓ).variation := by
    have : Nonempty (Fin (deg ℓ) ⊕ Fin 1) := ⟨Sum.inr 0⟩
    calc (V ℓ).variation Set.univ = ∫⁻ x, 1 ∂(V ℓ).variation := by simp
      _ ≤ _ := lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ _
  have hle (ℓ : I) : ((V ℓ).map (fermionRestrict (deg ℓ) 1)).variation Set.univ ≤
      ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(V ℓ).variation :=
    (markedPush_variation_le (V ℓ)).trans (hvar ℓ)
  refine ⟨fun ℓ => ⟨lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top (hW ℓ) (hle ℓ))⟩, fun N => ?_⟩
  have hsum : Summable (fun ℓ => (ENNReal.ofReal (ρ ^ deg ℓ * (Real.sqrt s) ^ deg ℓ *
        s ^ (ordinaryJetOrder (dirs ℓ) + 1) / s ^ 2) *
        ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(V ℓ).variation).toReal) :=
    ENNReal.summable_toReal hmass
  have hc0 : 0 ≤ c := by linarith
  refine Summable.of_nonneg_of_le (fun ℓ => ?_) (fun ℓ => ?_)
    (hsum.mul_left (s ^ 2 / (Real.sqrt s) ^ N / s))
  · split_ifs
    · exact mul_nonneg (pow_nonneg (mul_nonneg (planeSlotConst_nonneg D) hR) _)
        ENNReal.toReal_nonneg
    · exact le_rfl
  · by_cases h : deg ℓ = N
    · simp only [h, ite_true]
      subst h
      have hm := ENNReal.toReal_mono (hW ℓ) (hle ℓ)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hconst ℓ).le]
      have hv : ((V ℓ).map (fermionRestrict (deg ℓ) 1)).variation.real Set.univ =
          (((V ℓ).map (fermionRestrict (deg ℓ) 1)).variation Set.univ).toReal := rfl
      rw [← hv] at hm
      have hv0 : 0 ≤ ((V ℓ).map (fermionRestrict (deg ℓ) 1)).variation.real Set.univ :=
        ENNReal.toReal_nonneg
      set o := ordinaryJetOrder (dirs ℓ) with ho
      have ho2 : o ≤ 2 * deg ℓ := by
        calc o ≤ ∑ _x : Fin (deg ℓ), 2 := Finset.sum_le_sum fun x _ => hlen ℓ x
          _ = 2 * deg ℓ := by simp [mul_comm]
      have hpow : (planeSlotConst D * R) ^ o ≤ ρ ^ deg ℓ * s ^ o := by
        calc (planeSlotConst D * R) ^ o ≤ (c * s) ^ o :=
              pow_le_pow_left₀ (mul_nonneg (planeSlotConst_nonneg D) hR) hRs _
          _ = c ^ o * s ^ o := mul_pow _ _ _
          _ ≤ ρ ^ deg ℓ * s ^ o := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc c ^ o ≤ c ^ (2 * deg ℓ) := pow_le_pow_right₀ hc ho2
                _ = (c ^ 2) ^ deg ℓ := by rw [pow_mul]
                _ ≤ ρ ^ deg ℓ := pow_le_pow_left₀ (by positivity) hρc _
      have hsq : 0 < (Real.sqrt s) ^ deg ℓ := by positivity
      calc (planeSlotConst D * R) ^ o *
            ((V ℓ).map (fermionRestrict (deg ℓ) 1)).variation.real Set.univ
          ≤ (ρ ^ deg ℓ * s ^ o) * ((∫⁻ x, referencePlanar_steinerWeight κ (r • x)
              ∂(V ℓ).variation)).toReal := by
            exact mul_le_mul hpow hm hv0 (by positivity)
        _ = s ^ 2 / (Real.sqrt s) ^ deg ℓ / s *
            (ρ ^ deg ℓ * (Real.sqrt s) ^ deg ℓ * s ^ (o + 1) / s ^ 2 *
              (∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(V ℓ).variation).toReal) := by
            field_simp
            ring
    · simp only [h, ite_false]
      exact mul_nonneg (by positivity) ENNReal.toReal_nonneg

/-- The branch derivatives of the Taylor trim of a one-source row have length at most two. -/
theorem markedTrim_directions_length_le_two {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 1 dirs) (hDirs : ∀ i, (dirs i).length ≤ 2)
    (b : trim.Branch) (i : Fin f) : (trim.directions b i).length ≤ 2 := by
  cases trim with
  | keep => exact hDirs i
  | quadratic hf hm h => exact absurd hm (by decide)
  | slope hf hm h => exact absurd hm (by decide)
  | quartic hf hm h => exact absurd hm (by decide)
  | marked hf hm h =>
    simp only [NativePositionTrim.directions, nativeSquareFirstTrimDirs]
    split <;> simp

/-- **Size data of the Taylor trimmed one-source family.**  A finite one-source plane family
mass of the rows at engineering scale `r / 2` and spatial scale `r` gives the plane size data of
the fermion restrictions of their Taylor trims (`markedTrimRows`) at every radius `R` with
`planeSlotConst D * R ≤ c * (r / 2)`, `1 ≤ c` and `c ^ 2 ≤ ρ`: the one-source analogue of the
trimmed-size step of `planeLabelTrim_hasSum_of_pretrimMasses`. -/
theorem planeLabelSizeData_markedTrimRows (D : AdaptedInfraredCutoffData) {I : Type*}
    (deg : I → ℕ) (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
    (M : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (trim : ∀ ℓ, NativePositionTrim (deg ℓ) 1 (dirs ℓ)) (hdeg : ∀ ℓ, 0 < deg ℓ)
    (hlen : ∀ ℓ k, (dirs ℓ k).length ≤ 2) {κ ρ r c R : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hr : 0 < r)
    (hmass : nativeJetPlaneFamilyMass (m := 1) deg κ ρ (r / 2) r dirs M < ⊤)
    (hR : 0 ≤ R) (hc : 1 ≤ c) (hRs : planeSlotConst D * R ≤ c * (r / 2)) (hρc : c ^ 2 ≤ ρ) :
    PlaneLabelSizeData D (fun x : MarkedTrimLabel deg dirs trim => deg x.1)
      (markedTrimDirs deg dirs trim) (markedTrimRows deg dirs M trim) R := by
  classical
  have hfin : ∀ ℓ, IsFiniteMeasure (M ℓ).variation := by
    intro ℓ
    have : Nonempty (Fin (deg ℓ) ⊕ Fin 1) := ⟨Sum.inr 0⟩
    refine ⟨lt_of_le_of_lt ?_ (markedFamilyMass_steiner_lt_top deg κ ρ (r / 2) r hρ
      (half_pos hr) dirs M hmass.ne ℓ)⟩
    calc (M ℓ).variation Set.univ = ∫⁻ x, 1 ∂(M ℓ).variation := by simp
      _ ≤ _ := lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le _
  have hb := nativePositionTrimFamily_plane_mass_le trim hdeg κ ρ r hκ hρ.le hr 1 M hfin
  have hbLt : nativeJetPlaneFamilyMass (m := 1) (fun b : NativePositionTrimFamilyLabel trim => deg b.1)
      κ ρ (r / 2) (r / 2) (fun b => (trim b.1).directions b.2)
      (nativePositionTrimFamily trim nativePositionTrimGeometryP 1 M) < ⊤ := by
    refine hb.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num)
      ENNReal.ofReal_lt_top) ?_)
    simpa using hmass
  have hrows : markedTrimRows deg dirs M trim =
      fun x => (nativePositionTrimFamily trim nativePositionTrimGeometryP 1 M x).map
        (fermionRestrict (deg x.1) 1) := by
    funext x
    simp [markedTrimRows, nativePositionTrimFamily]
  rw [hrows]
  exact planeLabelSizeData_markedPush D (fun x : MarkedTrimLabel deg dirs trim => deg x.1)
    (markedTrimDirs deg dirs trim) (nativePositionTrimFamily trim nativePositionTrimGeometryP 1 M)
    hκ.le hρ (half_pos hr)
    (fun x k => markedTrim_directions_length_le_two (trim x.1) (hlen x.1) x.2 k) hbLt.ne hR hc
    hRs hρc

end TiltedIsing.Impl.Reference.Packet7R1
