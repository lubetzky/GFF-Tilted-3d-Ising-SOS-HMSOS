-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldSectionMoment
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldIncident
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLine
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionDenominator
import Mathlib.Tactic

/-! # Reduced emitted columns for the planar UV sections -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Matrix

/-- The site-and-flavour denominator of the emitted maps has the
same individual flavour blocks as the vacuum inverse. This
identification holds before any wave is passed through the blocks. -/
theorem physicalT3_nativeUVSectionFieldReduced_eq_blocks
    {m : ℕ} (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {M : ℝ} (hM : VacuumPlanarMemberInverseReserves P O M) (j₀ : Fin 2)
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) :
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O j₀ V ix
    let b (x : V × Fin 2) := ix.symm ((jetBlackLabel x.2,JetMultiIndex.zero),x.1)
    let w (x : V × Fin 2) (a : JetMultiIndex) := ix.symm ((jetWhiteLabel x.2,a),x.1)
    let L : Matrix (V × Fin 2) (Fin m) ℂ := fun x u => if u = b x then 1 else 0
    let R : Matrix (Fin m) (V × Fin 2) ℂ := fun u x => ∑ a : Option (Fin 2),
      if u = w x (a.elim JetMultiIndex.zero JetMultiIndex.unit) then
        lastMode_compensatingJetCoefficient P x.2 a else 0
    let f (a : Fin 2) (x : Pt) := shellInverseFourierInterpolation
      (fun q => vacuumPlanarSectionDiagonal O j₀ a q * vacuumPlanarSectionJet P a q)
      (rgIntegerDisplacement x)
    let block (a : Fin 2) : Matrix V V ℂ := 1 + Matrix.of (fun x y => f a (x.val-y.val))
    let D := 1 + (L*C)*R
    D = Matrix.blockDiagonal block ∧ D⁻¹ = Matrix.blockDiagonal (fun a => (block a)⁻¹) := by
  classical
  intro C b w L R f block D
  let G := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O j₀)
  have hL (x : V × Fin 2) (u : Fin m) : (L*C) x u = C (b x) u := by
    change (∑ i, L x i * C i u) = _
    simp [L,ite_mul]
  have hR (x y : V × Fin 2) :
      ((L*C)*R) x y = ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient P y.2 a *
        C (b x) (w y (a.elim JetMultiIndex.zero JetMultiIndex.unit)) := by
    change (∑ i, (L*C) x i * R i y) = _
    simp only [R,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hL]
    apply Finset.sum_congr rfl
    intro a _
    exact mul_comm _ _
  have hb (u : Fin 2) : infraredLabelFlavor (jetBlackLabel u) = u := by fin_cases u <;> decide
  have hw (u : Fin 2) : infraredLabelFlavor (jetWhiteLabel u) = u := by fin_cases u <;> decide
  have hCol (x y : V) (u v : Fin 2) (a : JetMultiIndex) (h : u ≠ v) :
      C (b (x,u)) (w (y,v) a) = 0 := by
    simp only [C,b,w,vacuumPlanarSpatial_sectionCutoffMatrix,Equiv.apply_symm_apply,
      sourceRGShellPairing,jetKernelOneStepShellPairingData,jetKernelOneStepShellPairing,
      hb,hw,h,and_false,ite_false]
  have hSame (x y : V) (u : Fin 2) :
      ((L*C)*R) (x,u) (y,u) = f u (x.val-y.val) := by
    rw [hR]
    simp only [C,b,w,vacuumPlanarSpatial_sectionCutoffMatrix,Equiv.apply_symm_apply]
    have htrans (a : JetMultiIndex) :
        G.value ((jetBlackLabel u,JetMultiIndex.zero),x.val) ((jetWhiteLabel u,a),y.val) =
          G.value ((jetBlackLabel u,JetMultiIndex.zero),x.val-y.val) ((jetWhiteLabel u,a),0) := by
      simpa only [sub_add_cancel,zero_add] using
        G.translate y.val ((jetBlackLabel u,JetMultiIndex.zero),x.val-y.val) ((jetWhiteLabel u,a),0)
    change (∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient P u a *
      G.value ((jetBlackLabel u,JetMultiIndex.zero),x.val)
        ((jetWhiteLabel u,a.elim JetMultiIndex.zero JetMultiIndex.unit),y.val)) = _
    simp_rw [htrans]
    exact vacuumPlanarSpatial_compensatedLine_eq_inverse O (vacuumPlanarSectionDiagonal O j₀)
      P u (x.val-y.val) (vacuumPlanarSpatial_sectionDiagonal_white_integrable P O hM j₀ u)
  have hD : D = Matrix.blockDiagonal block := by
    ext ⟨x,u⟩ ⟨y,v⟩
    change ((1 : Matrix (V × Fin 2) (V × Fin 2) ℂ) + (L*C)*R) (x,u) (y,v) = _
    rw [Matrix.add_apply, Matrix.blockDiagonal_apply]
    by_cases h : u = v
    · subst v
      simp [hSame,block,Matrix.one_apply,Matrix.of_apply]
    · have hxy : (x,u) ≠ (y,v) := fun e => h (congrArg Prod.snd e)
      rw [hR]
      simp [Matrix.one_apply,hxy,hCol x y u v _ h,h]
  have hn (a : Fin 2) : (block a).det ≠ 0 := ((hM j₀ a).2.2.2.2.2.2 V).1
  refine ⟨hD,?_⟩
  rw [hD]
  exact vacuumPlanarSpatial_blockDiagonal_inv block hn

private theorem mulVec_blockDiagonal_at {X F : Type*} [Fintype X] [Fintype F] [DecidableEq F]
    (A : F → Matrix X X ℂ) (v : X × F → ℂ) (x : X) (f : F) :
    (Matrix.blockDiagonal A *ᵥ v) (x,f) = (A f *ᵥ fun y => v (y,f)) x := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The black outgoing column of the actual full inverse reduces to
the direct inverse wave on the selected flavour. Every other flavour
at the outer zero jet has coefficient zero. -/
theorem physicalT3_nativeUVSectionBlackZeroJetColumn_eq
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M) (j₀ : Fin 2) {n : ℕ}
    (V : Finset Pt) (ix : Fin n ≃ JetLeg × V) (i : Fin G.modes) (x : V) (f : Fin 2) :
    let Γ := torusFirstStepModePeriodLattice T
    let N : ℂ := Fintype.card (Pt ⧸ Γ)
    let q := finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) (G.grid i)
    let w := (G.grid i).1
    let b (x : V × Fin 2) := ix.symm ((jetBlackLabel x.2,JetMultiIndex.zero),x.1)
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O j₀ V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let a (x : Pt) := shellInverseFourierInterpolation
      (fun k => vacuumPlanarSectionDiagonal O j₀ w k * vacuumPlanarSectionJet P w k)
      (rgIntegerDisplacement x)
    let A : Matrix V V ℂ := fun x y => a (x.val-y.val)
    let χ (x : Pt) := Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))
    let v (j : Fin n) := (vacuumPlanarSpatial_gridEmit G O V ix (blackVector j)) (i.castLE (by omega))
    ((1+C*J.transpose)⁻¹ *ᵥ v) (b (x,f)) =
      if f = w then N⁻¹ * ((1+A)⁻¹ *ᵥ (fun y : V => χ y.val)) x else 0 := by
  classical
  intro Γ N q w b C J a A χ v
  let L : Matrix (V × Fin 2) (Fin n) ℂ := fun x u => if u = b x then 1 else 0
  let R : Matrix (Fin n) (V × Fin 2) ℂ := fun u x => ∑ t : Option (Fin 2),
    if u = ix.symm ((jetWhiteLabel x.2,t.elim JetMultiIndex.zero JetMultiIndex.unit),x.1) then
      lastMode_compensatingJetCoefficient P x.2 t else 0
  let D := 1 + (L*C)*R
  let block (f : Fin 2) : Matrix V V ℂ := 1 + Matrix.of (fun x y =>
    shellInverseFourierInterpolation
      (fun k => vacuumPlanarSectionDiagonal O j₀ f k * vacuumPlanarSectionJet P f k)
      (rgIntegerDisplacement (x.val-y.val)))
  have hDet : (1+J.transpose*C).det ≠ 0 :=
    (vacuumPlanarSpatial_sectionAbsorption_of_memberInverseReserves P O M hM j₀
      (vacuumPlanarSpatial_sectionDiagonal_white_integrable P O hM j₀) V ix).1
  have hi₀ : L *ᵥ ((1+C*J.transpose)⁻¹ *ᵥ v) = D⁻¹ *ᵥ (L *ᵥ v) :=
    (vacuumPlanarSpatial_sectionFieldInverse_eq_reduced P V ix C v 0 hDet).2.1
  have hD : D⁻¹ = Matrix.blockDiagonal (fun g => (block g)⁻¹) :=
    (physicalT3_nativeUVSectionFieldReduced_eq_blocks P O hM j₀ V ix).2
  have hL (p : V × Fin 2) (u : Fin n → ℂ) : (L *ᵥ u) p = u (b p) := by
    simp only [Matrix.mulVec,dotProduct,L,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
  have hv (p : V × Fin 2) : (L *ᵥ v) p = if p.2 = w then N⁻¹ * χ p.1.val else 0 := by
    rw [hL]
    exact vacuumPlanarSpatial_gridEmit_black_zeroJet G O V ix p.1 p.2 i
  rw [← hL (x,f) ((1+C*J.transpose)⁻¹ *ᵥ v), hi₀, hD, mulVec_blockDiagonal_at]
  simp_rw [hv]
  by_cases hf : f = w
  · subst f
    simp only [ite_eq_left rfl]
    change ((block w)⁻¹ *ᵥ (N⁻¹ • (fun y : V => χ y.val))) x = _
    rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
    rfl
  · simp [hf, Matrix.mulVec, dotProduct]

/-- On the white zero jet, the actual full transpose inverse leaves
the bare incident wave and subtracts the unabsorbed site row tested
against the reduced transpose wave with the full onsite jet symbol. -/
theorem physicalT3_nativeUVSectionWhiteZeroJetColumn_eq
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M) (j₀ : Fin 2) {n : ℕ}
    (V : Finset Pt) (ix : Fin n ≃ JetLeg × V) (i : Fin G.modes) (x : V) (f : Fin 2) :
    let Γ := torusFirstStepModePeriodLattice T
    let q := finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) (G.grid i)
    let w := (G.grid i).1
    let z (x : V × Fin 2) (d : JetMultiIndex) := ix.symm ((jetWhiteLabel x.2,d),x.1)
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O j₀ V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let a (x : Pt) := shellInverseFourierInterpolation
      (fun k => vacuumPlanarSectionDiagonal O j₀ w k * vacuumPlanarSectionJet P w k)
      (rgIntegerDisplacement x)
    let c (x : Pt) := shellInverseFourierInterpolation
      (vacuumPlanarSectionDiagonal O j₀ w) (rgIntegerDisplacement x)
    let A : Matrix V V ℂ := fun x y => a (x.val-y.val)
    let χ (x : Pt) := Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))
    let t := (1+A.transpose)⁻¹ *ᵥ (fun y : V => χ (-y.val))
    let v (j : Fin n) := (vacuumPlanarSpatial_gridEmit G O V ix (whiteVector j)) ⟨G.modes+i.val,by omega⟩
    ((1+J.transpose*C).transpose⁻¹ *ᵥ v) (z (x,f) JetMultiIndex.zero) =
      if f = w then χ (-x.val) -
        vacuumPlanarSectionJet P w q * ∑ y : V, c (y.val-x.val) * t y else 0 := by
  classical
  intro Γ q w z C J a c A χ t v
  let b (x : V × Fin 2) := ix.symm ((jetBlackLabel x.2,JetMultiIndex.zero),x.1)
  let L : Matrix (V × Fin 2) (Fin n) ℂ := fun x u => if u = b x then 1 else 0
  let R : Matrix (Fin n) (V × Fin 2) ℂ := fun u x => ∑ d : Option (Fin 2),
    if u = z x (d.elim JetMultiIndex.zero JetMultiIndex.unit) then
      lastMode_compensatingJetCoefficient P x.2 d else 0
  let D := 1 + (L*C)*R
  let block (f : Fin 2) : Matrix V V ℂ := 1 + Matrix.of (fun x y =>
    shellInverseFourierInterpolation
      (fun k => vacuumPlanarSectionDiagonal O j₀ f k * vacuumPlanarSectionJet P f k)
      (rgIntegerDisplacement (x.val-y.val)))
  let j := vacuumPlanarSectionJet P w q
  have hDet : (1+J.transpose*C).det ≠ 0 :=
    (vacuumPlanarSpatial_sectionAbsorption_of_memberInverseReserves P O M hM j₀
      (vacuumPlanarSpatial_sectionDiagonal_white_integrable P O hM j₀) V ix).1
  have hi₀ : (1+J.transpose*C).transpose⁻¹ *ᵥ v =
      v - (L*C).transpose *ᵥ (D.transpose⁻¹ *ᵥ (R.transpose *ᵥ v)) := by
    rw [Matrix.transpose_add,Matrix.transpose_one]
    exact (vacuumPlanarSpatial_sectionFieldInverse_eq_reduced P V ix C 0 v hDet).2.2
  have hD : D.transpose⁻¹ = Matrix.blockDiagonal (fun g => (block g)⁻¹.transpose) := by
    rw [← Matrix.transpose_nonsing_inv,
      (physicalT3_nativeUVSectionFieldReduced_eq_blocks P O hM j₀ V ix).2,
      Matrix.blockDiagonal_transpose]
  have hv (p : V × Fin 2) (d : JetMultiIndex) : v (z p d) =
      if p.2 = w then jetLegMultiplier (jetWhiteLabel p.2) d q * χ (-p.1.val) else 0 :=
    vacuumPlanarSpatial_gridEmit_white_jet G O V ix p.1 p.2 i d
  have hR (p : V × Fin 2) : (R.transpose *ᵥ v) p = if p.2 = w then j * χ (-p.1.val) else 0 := by
    change (∑ u, R u p * v u) = _
    simp only [R,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hv]
    obtain ⟨y,g⟩ := p
    by_cases h : g = w
    · subst g
      simp only [ite_eq_left rfl]
      exact vacuumPlanarSpatial_whiteInputJet_factor P w q (χ (-y.val))
    · simp [h,Matrix.mulVec,dotProduct]
  let vT := D.transpose⁻¹ *ᵥ (R.transpose *ᵥ v)
  have hvT (y : V) (g : Fin 2) : vT (y,g) = if g = w then j * t y else 0 := by
    change (D.transpose⁻¹ *ᵥ (R.transpose *ᵥ v)) (y,g) = _
    rw [hD,mulVec_blockDiagonal_at]
    simp_rw [hR]
    by_cases h : g = w
    · subst g
      simp only [ite_eq_left rfl]
      change (((block w)⁻¹.transpose) *ᵥ (j • fun y : V => χ (-y.val))) y = _
      rw [Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul,Matrix.transpose_nonsing_inv,
        Matrix.transpose_add,Matrix.transpose_one]
      rfl
    · simp [h,Matrix.mulVec,dotProduct]
  have hL (p : V × Fin 2) (u : Fin n) : (L*C) p u = C (b p) u := by
    change (∑ k, L p k * C k u) = _
    simp only [L,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hb (g : Fin 2) : infraredLabelFlavor (jetBlackLabel g) = g := by fin_cases g <;> decide
  have hw (g : Fin 2) : infraredLabelFlavor (jetWhiteLabel g) = g := by fin_cases g <;> decide
  have hCov (y : V) : C (b (y,w)) (z (x,f) JetMultiIndex.zero) =
      if f = w then c (y.val-x.val) else 0 := by
    by_cases h : f = w
    · subst f
      simp only [ite_eq_left rfl,C,b,z,vacuumPlanarSpatial_sectionCutoffMatrix,Equiv.apply_symm_apply]
      let H := sourceRGShellPairing O (vacuumPlanarSectionDiagonal O j₀)
      have he := H.translate x.val
        ((jetBlackLabel w,JetMultiIndex.zero),y.val-x.val) ((jetWhiteLabel w,JetMultiIndex.zero),0)
      have ht : H.value ((jetBlackLabel w,JetMultiIndex.zero),y.val) ((jetWhiteLabel w,JetMultiIndex.zero),x.val) =
          H.value ((jetBlackLabel w,JetMultiIndex.zero),y.val-x.val)
            ((jetWhiteLabel w,JetMultiIndex.zero),0) := by
        simpa only [sub_add_cancel,zero_add] using he
      change H.value _ _ = _
      rw [ht]
      simpa only [c,ite_true,jetLegMultiplier_zero,one_mul] using vacuumPlanarSpatial_line_eq_inverse O
        (vacuumPlanarSectionDiagonal O j₀) w JetMultiIndex.zero (y.val-x.val)
    · have hn : w ≠ f := Ne.symm h
      simp only [C,b,z,vacuumPlanarSpatial_sectionCutoffMatrix,Equiv.apply_symm_apply,
        sourceRGShellPairing,jetKernelOneStepShellPairingData,jetKernelOneStepShellPairing,
        hb,hw,hn,h,and_false,ite_false]
  have hLine : ((L*C).transpose *ᵥ vT) (z (x,f) JetMultiIndex.zero) =
      if f = w then j * ∑ y : V, c (y.val-x.val) * t y else 0 := by
    simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.transpose_apply,hL,hvT,
      mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,hCov]
    split_ifs
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring
    · simp
  rw [hi₀,Pi.sub_apply,hLine,hv]
  simp only [jetLegMultiplier_zero,one_mul]
  split_ifs <;> simp [j]

private theorem black_comp_coord {n m d : ℕ} (E : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (B W : Fin n → Fin m → ℂ) (RB RW : Fin m → Fin m → ℂ)
    (i : Fin n) (j : Fin (2*d)) :
    E (firstStepGaussianLinearGeneratorMap RB RW
      (firstStepGaussianLinearGeneratorMap B W (blackVector i))) j =
      ∑ k, B i k * (Matrix.of RB *ᵥ fun l => E (blackVector l) j) k := by
  rw [firstStepGaussianLinearGeneratorMap_black B W i]
  simp only [map_sum,map_smul,firstStepGaussianLinearGeneratorMap_black RB RW,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.of_apply]

private theorem white_comp_coord {n m d : ℕ} (E : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (B W : Fin n → Fin m → ℂ) (RB RW : Fin m → Fin m → ℂ)
    (i : Fin n) (j : Fin (2*d)) :
    E (firstStepGaussianLinearGeneratorMap RB RW
      (firstStepGaussianLinearGeneratorMap B W (whiteVector i))) j =
      ∑ k, W i k * (Matrix.of RW *ᵥ fun l => E (whiteVector l) j) k := by
  rw [firstStepGaussianLinearGeneratorMap_white B W i]
  simp only [map_sum,map_smul,firstStepGaussianLinearGeneratorMap_white RB RW,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.of_apply]

private theorem fermiPhase_black (p : Fin 2 → ℝ × ℝ) (f : Fin 2) (x : Pt) :
    vacuumPlanarSpatial_jetPhase p (vacuumPlanarSpatial_flavorColor (f,0)) x =
      Complex.exp (Complex.I * (momentumPairing (p f) (rgIntegerDisplacement x) : ℂ)) := by
  fin_cases f <;> rfl

private theorem fermiPhase_white (p : Fin 2 → ℝ × ℝ) (f : Fin 2) (x : Pt) :
    vacuumPlanarSpatial_jetPhase p (vacuumPlanarSpatial_flavorColor (f,1)) x =
      Complex.exp (Complex.I * (momentumPairing (p f) (rgIntegerDisplacement (-x)) : ℂ)) := by
  have hf : infraredLabelFlavor (vacuumPlanarSpatial_flavorColor (f,1)) = f := by
    fin_cases f <;> rfl
  have hs : (vacuumPlanarSpatial_flavorColor (f,1)).val % 2 ≠ 0 := by
    fin_cases f <;> decide
  simp only [vacuumPlanarSpatial_jetPhase,infraredSignedMomentum,hf,hs,ite_false]
  congr 1
  simp only [sourceMomentumDot,momentumPairing,rgIntegerDisplacement,Prod.fst_neg,Prod.snd_neg]
  push_cast
  ring

/-- The full inverse, evaluated between the actual outer lift and
native grid evaluation, gives the two scalar reduced convolutions.
Here the native projection acts on the grid columns afterwards. -/
theorem physicalT3_nativeUVSectionLiftedColumns_eq
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {M₀ : ℝ}
    (hM : VacuumPlanarMemberInverseReserves P O M₀) (j₀ : Fin 2)
    {n m : ℕ} (V : Finset Pt) (ix : Fin m ≃ JetLeg × V)
    (B W : Fin n → V → ℂ) (h : Fin n) (i : Fin G.modes) :
    let Γ := torusFirstStepModePeriodLattice T
    let N : ℂ := Fintype.card (Pt ⧸ Γ)
    let q := finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) (G.grid i)
    let w := (G.grid i).1
    let p := O.shell.p w
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O j₀ V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let d := vacuumPlanarSectionDiagonal O j₀ w
    let j := vacuumPlanarSectionJet P w q
    let c (x : Pt) := shellInverseFourierInterpolation d (rgIntegerDisplacement x)
    let a (x : Pt) := shellInverseFourierInterpolation (fun k => d k * vacuumPlanarSectionJet P w k)
      (rgIntegerDisplacement x)
    let χ (r : ℝ × ℝ) (x : Pt) := Complex.exp
      (Complex.I * (momentumPairing r (rgIntegerDisplacement x) : ℂ))
    let A : Matrix V V ℂ := fun x y => a (x.val-y.val)
    let u := (1+A)⁻¹ *ᵥ (fun y : V => χ q y.val)
    let t := (1+A.transpose)⁻¹ *ᵥ (fun y : V => χ q (-y.val))
    let v (x : V) := χ q (-x.val) - j * ∑ y : V, c (y.val-x.val) * t y
    let E := vacuumPlanarSpatial_gridEmit G O V ix
    let L := firstStepGaussianLinearGeneratorMap
      (vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0 B)
      (vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1 W)
    let R := firstStepGaussianLinearGeneratorMap
      ((1+C*J.transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      ((1+J.transpose*C).transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
    (E (R (L (blackVector h)))) (i.castLE (by omega)) =
      N⁻¹ * ∑ x : V, B h x * (χ p x.val * u x) ∧
    (E (R (L (whiteVector h)))) ⟨G.modes+i.val,by omega⟩ =
      ∑ x : V, W h x * (χ p (-x.val) * v x) := by
  classical
  intro Γ N q w p C J d j c a χ A u t v E L R
  have hb (f : Fin 2) : vacuumPlanarSpatial_flavorColor (f,0) = jetBlackLabel f := by
    fin_cases f <;> rfl
  have hw (f : Fin 2) : vacuumPlanarSpatial_flavorColor (f,1) = jetWhiteLabel f := by
    fin_cases f <;> rfl
  constructor
  · dsimp only [L,R]
    rw [black_comp_coord E (vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0 B)
      (vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1 W)
      ((1+C*J.transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      ((1+J.transpose*C).transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      h (i.castLE (by omega)), vacuumPlanarSpatial_fieldLift_mulVec]
    simp_rw [fermiPhase_black,hb]
    change (∑ f : Fin 2, ∑ x : V, (B h x * χ (O.shell.p f) x.val) *
      (((1+C*J.transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ) *ᵥ
        (fun l => E (blackVector l) (i.castLE (by omega)))) (ix.symm ((jetBlackLabel f,JetMultiIndex.zero),x))) = _
    simp_rw [show ∀ (f : Fin 2) (x : V), (((1+C*J.transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ) *ᵥ
        (fun l => E (blackVector l) (i.castLE (by omega)))) (ix.symm ((jetBlackLabel f,JetMultiIndex.zero),x)) =
          if f = w then N⁻¹ * u x else 0 from fun f x =>
      physicalT3_nativeUVSectionBlackZeroJetColumn_eq G P O hM j₀ V ix i x f]
    rw [Finset.sum_eq_single w,Finset.mul_sum]
    · simp only [ite_true,p]
      apply Finset.sum_congr rfl
      intro x _
      ring
    · intro f _ hf
      simp [hf]
    · simp
  · dsimp only [L,R]
    rw [white_comp_coord E (vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0 B)
      (vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1 W)
      ((1+C*J.transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      ((1+J.transpose*C).transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      h ⟨G.modes+i.val,by omega⟩, vacuumPlanarSpatial_fieldLift_mulVec]
    simp_rw [fermiPhase_white,hw]
    change (∑ f : Fin 2, ∑ x : V, (W h x * χ (O.shell.p f) (-x.val)) *
      (((1+J.transpose*C).transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ) *ᵥ
        (fun l => E (whiteVector l) ⟨G.modes+i.val,by omega⟩)) (ix.symm ((jetWhiteLabel f,JetMultiIndex.zero),x))) = _
    simp_rw [show ∀ (f : Fin 2) (x : V), (((1+J.transpose*C).transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ) *ᵥ
        (fun l => E (whiteVector l) ⟨G.modes+i.val,by omega⟩)) (ix.symm ((jetWhiteLabel f,JetMultiIndex.zero),x)) =
          if f = w then v x else 0 from fun f x =>
      physicalT3_nativeUVSectionWhiteZeroJetColumn_eq G P O hM j₀ V ix i x f]
    rw [Finset.sum_eq_single w]
    · simp only [ite_true,p,mul_assoc]
    · intro f _ hf
      simp [hf]
    · simp

end TiltedIsing.Impl.RG.Packet3
