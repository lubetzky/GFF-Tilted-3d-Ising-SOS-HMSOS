-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReceivingLabelledSeries
public import TiltedIsing.Impl.Reference.ReceivingSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedRecursiveSeries
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.ReceivingContractions
import TiltedIsing.Impl.Reference.ReceivingParity
import Mathlib.Tactic

/-! # Rooted ordinary-order expansion of the actual one-source shell -/

public section

open PowerSeries

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem hasSum_basis_multilinear_of_slotCoordinates
    {n : ℕ} {I : Fin n → Type} {E K : Type*} [Fintype K] [AddCommGroup E] [Module ℂ E]
    (b : Module.Basis K ℂ E) (F : MultilinearMap ℂ (fun _ : Fin n => E) ℂ)
    (Y : ∀ i, I i → E) (V : Fin n → E)
    (hs : ∀ i u, Summable (fun l => ‖b.coord u (Y i l)‖))
    (hV : ∀ i u, HasSum (fun l => b.coord u (Y i l)) (b.coord u (V i))) :
    HasSum (fun p : ∀ i, I i => F (fun i => Y i (p i))) (F V) := by
  classical
  have hM (Z : Fin n → E) : F Z =
      ∑ u : Fin n → K, (∏ i, b.coord (u i) (Z i)) * F (fun i => b (u i)) := by
    conv_lhs => rw [← funext (fun i : Fin n => b.sum_repr (Z i))]
    simp only [F.map_sum, F.map_smul_univ, smul_eq_mul, Module.Basis.coord_apply]
  have hprod (u : Fin n → K) :
      HasSum (fun p : ∀ i, I i => ∏ i, b.coord (u i) (Y i (p i))) (∏ i, b.coord (u i) (V i)) := by
    have hp := GMT17Printed.hasSum_fin_product (fun i l => b.coord (u i) (Y i l)) (fun i => hs i (u i))
    rwa [show (∏ i, ∑' l, b.coord (u i) (Y i l)) = ∏ i, b.coord (u i) (V i) from
      Finset.prod_congr rfl (fun i _ => (hV i (u i)).tsum_eq)] at hp
  rw [hM V]
  exact (hasSum_sum (s := Finset.univ) fun u _ => (hprod u).mul_right
    (F (fun i => b (u i)))).congr_fun fun p => hM (fun i => Y i (p i))

/-- At each ordinary order the marked shell coefficient is a sum over one
independent source label and the prescribed number of ordinary labels.
The incoming field division is applied to the source slot. Its factor is
absent from the ordinary slots, which come from the prepared input. -/
theorem nativeMarkedOrder_hasSum_of_coordinateRows
    {I H : Type}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (j n : ℕ) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L)
    let S := gmt20NativeSourcePotential P packet7C3UVProfile c packet7Gaussian g w w j L
    let div := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
    let C := nativeReceivingCovariance D g L j
    let b := basis (irDim c L)
    ∀ (Y : I → Alg (irDim c L)) (Z : H → Alg (irDim c L)),
      (∀ u, Summable (fun i => ‖b.coord u (Y i)‖)) →
      (∀ u, HasSum (fun i => b.coord u (Y i)) (b.coord u A)) →
      (∀ u, Summable (fun i => ‖b.coord u (Z i)‖)) →
      (∀ u, HasSum (fun i => b.coord u (Z i)) (b.coord u S)) →
      ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
        HasSum (fun p : H × (Fin n → I) => (n.factorial : ℂ)⁻¹ *
          read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
            (fun i => splitAlg (substitute (Fin.cons (α := fun _ => Alg (irDim c L)) (div (Z p.1)) (Y ∘ p.2) i))))))
          (read (coeff n (markedStepLogSeries (partialWick C) (substitute A) (substitute (div S))))) := by
  intro c P V A S div C b Y Z hYs hY hZs hZ read
  let Slot : Fin (n+1) → Type := Fin.cases H (fun _ => I)
  let Rows : ∀ i, Slot i → Alg (irDim c L) :=
    Fin.cases (motive := fun i => Slot i → Alg (irDim c L)) (div ∘ Z) (fun _ => Y)
  let End : Fin (n+1) → Alg (irDim c L) := Fin.cons (div S) (fun _ => A)
  let F := centeredCumulantTest (Matrix.diagonal C) (n := n+1) read
  have hh (u) (X : Alg (irDim c L)) : b.coord u (div X) =
      (nativeDivisor D g j)⁻¹ ^ (u.card/2) * b.coord u X := coord_rescaleEven _ _ _
  have hRs (i u) : Summable (fun k => ‖b.coord u (Rows i k)‖) := by
    refine Fin.cases (motive := fun i => Summable (fun k => ‖b.coord u (Rows i k)‖))
      ?_ (fun _ => hYs u) i
    change Summable (fun k => ‖b.coord u (div (Z k))‖)
    simpa only [hh, norm_mul] using (hZs u).mul_left (‖(nativeDivisor D g j)⁻¹ ^ (u.card/2)‖)
  have hR (i u) : HasSum (fun k => b.coord u (Rows i k)) (b.coord u (End i)) := by
    refine Fin.cases (motive := fun i => HasSum (fun k => b.coord u (Rows i k)) (b.coord u (End i)))
      ?_ (fun _ => hY u) i
    change HasSum (fun k => b.coord u (div (Z k))) (b.coord u (div S))
    simpa only [hh] using (hZ u).mul_left ((nativeDivisor D g j)⁻¹ ^ (u.card/2))
  have hsum := (hasSum_basis_multilinear_of_slotCoordinates b F Rows End hRs hR).mul_left
    ((n.factorial : ℂ)⁻¹)
  have he := (Fin.consEquiv Slot).hasSum_iff.mpr hsum
  have hCoeff := coeff_nativeReceiving_markedStepLogSeries_eq_rootedCumulant D g L j S n
    (parityMap_gmt20NativeSourcePotential P packet7C3UVProfile c packet7Gaussian g w w j L)
  change coeff n (markedStepLogSeries (partialWick C) (substitute A) (substitute (div S))) =
    phiEmbed ((n.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (Fin.cons (α := fun _ => GaussianExternalAlgebra (irDim c L) (irDim c L))
          (splitAlg (substitute (div S))) (fun _ : Fin n => splitAlg (substitute A)))) at hCoeff
  rw [hCoeff, map_smul, map_smul, smul_eq_mul]
  have hEnd (i : Fin (n+1)) : splitAlg (substitute (End i)) =
      Fin.cons (α := fun _ => GaussianExternalAlgebra (irDim c L) (irDim c L))
          (splitAlg (substitute (div S))) (fun _ : Fin n => splitAlg (substitute A)) i := by
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  have hV : F End = read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (Fin.cons (α := fun _ => GaussianExternalAlgebra (irDim c L) (irDim c L))
          (splitAlg (substitute (div S))) (fun _ : Fin n => splitAlg (substitute A))))) := by
    rw [show F End = _ from centeredCumulantTest_apply _ _ _]
    rw [funext hEnd]
  rw [hV] at he
  refine he.congr_fun fun p => ?_
  have hp (i : Fin (n+1)) :
      Rows i ((Fin.consEquiv Slot) p i) = Fin.cons (α := fun _ => Alg (irDim c L)) (div (Z p.1)) (Y ∘ p.2) i := by
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  change _ = (n.factorial : ℂ)⁻¹ * F (fun i => Rows i ((Fin.consEquiv Slot) p i))
  rw [funext hp]
  unfold F
  rw [centeredCumulantTest_apply]

end TiltedIsing.Impl.Reference.Packet7R1
