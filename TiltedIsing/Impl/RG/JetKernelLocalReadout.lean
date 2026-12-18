-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLocalization
import Mathlib.Tactic

/-!
# Exact local readout of the endpoint kernel

§5.4.1 [`sec:infrared-scales`], The readout is the source symbol jet.
The corrected white-jet coefficient is `+i v`, not `-i v`. All identities in this module concern the actual unpinned
endpoint kernels, with their exterior extension and jet multipliers.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A local quadratic is on-site before taking any norm. -/
theorem jetLocalQuadratic_isOnsite (p : Fin 2 → ℝ × ℝ) (w : Fin 2)
    (m : JetMultiIndex) (c : ℂ) : (jetLocalQuadratic p w m c).IsOnsite :=
  JetKernel.onsite_isOnsite _ _ _ _ _ _ _ _

/-- The local quartic is on-site before taking any norm. -/
theorem jetLocalQuartic_isOnsite (p : Fin 2 → ℝ × ℝ) (c : ℂ) :
    (jetLocalQuartic p c).IsOnsite :=
  JetKernel.onsite_isOnsite _ _ _ _ _ _ _ _

/-- Other-flavor quadratic coefficients vanish at the kernel symbol. -/
theorem jetLocalQuadratic_symbol_other (p : Fin 2 → ℝ × ℝ) (w w' : Fin 2)
    (hne : w ≠ w') (m : JetMultiIndex) (c : ℂ) (q : Fin 2 → ℝ × ℝ) :
    (jetLocalQuadratic p w m c).symbol 1 (jetQuadraticLabels w') q = 0 := by
  rw [(jetLocalQuadratic_isOnsite p w m c).symbol_eq]
  apply Finset.sum_eq_zero
  intro r _
  have hd : jetWordDelta (jetQuadraticWord w m)
      (fun i => (jetQuadraticLabels w' i, r i)) = 0 := by
    unfold jetWordDelta
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    intro j
    fin_cases w <;> fin_cases w' <;> fin_cases j <;>
      simp_all [jetQuadraticWord, jetQuadraticLabels, jetBlackLabel, jetWhiteLabel]
  rw [jetLocalQuadratic, JetKernel.onsite_value]
  simp [hd]

/-- Quadratic symbol including the flavor selector. -/
theorem jetLocalQuadratic_symbol_flavor (p : Fin 2 → ℝ × ℝ) (w w' : Fin 2)
    (m : JetMultiIndex) (c : ℂ) (q : Fin 2 → ℝ × ℝ) :
    (jetLocalQuadratic p w m c).symbol 1 (jetQuadraticLabels w') q =
      if w = w' then c * jetLegMultiplier (jetWhiteLabel w') m (q 1) else 0 := by
  by_cases h : w = w'
  · subst w'
    simp only [ite_true, jetLocalQuadratic_symbol]
  · rw [if_neg h, jetLocalQuadratic_symbol_other p w w' h]

/-- Corrected slope symbol including the flavor selector. -/
theorem jetLocalSlope_symbol_flavor (p : Fin 2 → ℝ × ℝ) (w w' : Fin 2)
    (a : Fin 2) (v : ℂ) (q : Fin 2 → ℝ × ℝ) :
    (jetLocalQuadratic p w (JetMultiIndex.unit a) (Complex.I * v)).symbol 1
      (jetQuadraticLabels w') q =
      if w = w' then v * (jetMomentumCoordinate (q 1) a : ℂ) else 0 := by
  by_cases h : w = w'
  · subst w'
    simp only [ite_true, jetLocalSlope_symbol]
  · rw [if_neg h, jetLocalQuadratic_symbol_other p w w' h]

/-- A local quartic has no quadratic component. -/
theorem jetLocalQuartic_symbol_quadratic (p : Fin 2 → ℝ × ℝ) (c : ℂ)
    (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ) :
    (jetLocalQuartic p c).symbol 1 α q = 0 :=
  JetKernel.onsite_symbol_of_degree_ne _ _ _ _ _ _ _ _ _ (by decide) _ _

/-- A local quadratic has no quartic component. -/
theorem jetLocalQuadratic_symbol_quartic (p : Fin 2 → ℝ × ℝ) (w : Fin 2)
    (m : JetMultiIndex) (c : ℂ) (α : Fin 4 → Fin 4) (q : Fin 4 → ℝ × ℝ) :
    (jetLocalQuadratic p w m c).symbol 3 α q = 0 :=
  JetKernel.onsite_symbol_of_degree_ne _ _ _ _ _ _ _ _ _ (by decide) _ _

/-- The actual endpoint kernel has the prescribed affine quadratic
symbol. In particular no endpoint coefficient is being read by fiat. -/
theorem JetKernel.localize_quadratic_symbol (p : Fin 2 → ℝ × ℝ) (s : ℝ)
    (l : JetLocalCoefficients) (w : Fin 2) (q : Fin 2 → ℝ × ℝ) :
    (JetKernel.localize p s l).symbol 1 (jetQuadraticLabels w) q =
      (s : ℂ) * l.nu w + ∑ a : Fin 2,
        l.slope w a * (jetMomentumCoordinate (q 1) a : ℂ) := by
  let M := JetKernel.finSum fun u : Fin 2 =>
    jetLocalQuadratic p u JetMultiIndex.zero ((s : ℂ) * l.nu u)
  let V := JetKernel.finSum fun ua : Fin 2 × Fin 2 =>
    jetLocalQuadratic p ua.1 (JetMultiIndex.unit ua.2) (Complex.I * l.slope ua.1 ua.2)
  have hM : M.IsOnsite := JetKernel.IsOnsite.finSum _ (fun _ => jetLocalQuadratic_isOnsite _ _ _ _)
  have hV : V.IsOnsite := JetKernel.IsOnsite.finSum _ (fun _ => jetLocalQuadratic_isOnsite _ _ _ _)
  have hQ := jetLocalQuartic_isOnsite p l.quartic
  change ((M.add V).add (jetLocalQuartic p l.quartic)).symbol 1 _ _ = _
  rw [(hM.add hV).symbol_add hQ, hM.symbol_add hV, jetLocalQuartic_symbol_quadratic,
    add_zero]
  simp only [M, V, JetKernel.IsOnsite.symbol_finSum _
    (fun _ => jetLocalQuadratic_isOnsite _ _ _ _), jetLocalQuadratic_symbol_flavor,
    jetLegMultiplier_zero, mul_one, jetLocalSlope_symbol_flavor,
    Fintype.sum_prod_type]
  simp
  simp only [jetLegMultiplier_white_unit]
  ring_nf <;> simp [Complex.I_sq]

/-- The actual endpoint kernel has the prescribed quartic symbol. -/
theorem JetKernel.localize_quartic_symbol (p : Fin 2 → ℝ × ℝ) (s : ℝ)
    (l : JetLocalCoefficients) (q : Fin 4 → ℝ × ℝ) :
    (JetKernel.localize p s l).symbol 3 id q = l.quartic := by
  let M := JetKernel.finSum fun u : Fin 2 =>
    jetLocalQuadratic p u JetMultiIndex.zero ((s : ℂ) * l.nu u)
  let V := JetKernel.finSum fun ua : Fin 2 × Fin 2 =>
    jetLocalQuadratic p ua.1 (JetMultiIndex.unit ua.2) (Complex.I * l.slope ua.1 ua.2)
  have hM : M.IsOnsite := JetKernel.IsOnsite.finSum _ (fun _ => jetLocalQuadratic_isOnsite _ _ _ _)
  have hV : V.IsOnsite := JetKernel.IsOnsite.finSum _ (fun _ => jetLocalQuadratic_isOnsite _ _ _ _)
  have hQ := jetLocalQuartic_isOnsite p l.quartic
  change ((M.add V).add (jetLocalQuartic p l.quartic)).symbol 3 _ _ = _
  rw [(hM.add hV).symbol_add hQ, hM.symbol_add hV, jetLocalQuartic_symbol]
  simp only [M, V, JetKernel.IsOnsite.symbol_finSum _
    (fun _ => jetLocalQuadratic_isOnsite _ _ _ _), jetLocalQuadratic_symbol_quartic,
    Finset.sum_const_zero, zero_add]

/-- Coordinates along a source momentum derivative. -/
theorem jetMomentumCoordinate_basis (a b : Fin 2) (t : ℝ) :
    jetMomentumCoordinate (t • jetMomentumBasis a) b = if b = a then t else 0 := by
  fin_cases a <;> fin_cases b <;> simp [jetMomentumBasis, jetMomentumCoordinate]

/-- The source readout after the corrected local embedding is exactly
the identity, including both slope coordinates and both flavors. -/
theorem JetKernel.localReadout_localize (p : Fin 2 → ℝ × ℝ) (s : ℝ) (hs : s ≠ 0)
    (l : JetLocalCoefficients) : (JetKernel.localize p s l).localReadout s = l := by
  have h0 (w : Fin 2) : (JetKernel.localize p s l).symbol 1 (jetQuadraticLabels w) 0 =
      (s : ℂ) * l.nu w := by
    rw [JetKernel.localize_quadratic_symbol]
    simp [jetMomentumCoordinate]
  have h1 (w : Fin 2) (a : Fin 2) :
      (fun t : ℝ => (JetKernel.localize p s l).symbol 1 (jetQuadraticLabels w)
        (fun _ => t • jetMomentumBasis a)) =
      (fun t : ℝ => (s : ℂ) * l.nu w + l.slope w a * (t : ℂ)) := by
    funext t
    rw [JetKernel.localize_quadratic_symbol]
    simp only [jetMomentumCoordinate_basis]
    fin_cases a <;> simp
  cases l with
  | mk nu slope quartic =>
    unfold JetKernel.localReadout
    congr 1
    · funext w
      change (JetKernel.localize p s _).symbol 1 _ 0 / (s : ℂ) = nu w
      rw [h0]
      field_simp [hs]
    · funext w a
      change deriv _ 0 = slope w a
      rw [h1]
      have hd : HasDerivAt (fun t : ℝ => (s : ℂ) * nu w + slope w a * (t : ℂ))
          (slope w a) 0 := by
        convert ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)).const_mul
          (slope w a)).const_add ((s : ℂ) * nu w) using 1 <;> simp
      exact hd.deriv
    · exact JetKernel.localize_quartic_symbol p s _ 0

end TiltedIsing.Impl.RG
