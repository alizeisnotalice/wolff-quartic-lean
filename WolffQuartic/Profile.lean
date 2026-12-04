import WolffQuartic.Density
import WolffQuartic.Parity
noncomputable section
namespace WolffQuartic

def cosineWave (k : Freq) (z : Torus) : ℂ :=
  (character k z + character (-k) z) / 2
def profilePolynomial (z : Torus) : ℂ :=
  synth (modes.map fun q => (q.1,(q.2:ℂ)/32)) z

theorem wave_sum (z : Torus) :
    profilePolynomial z = cosineWave (1,0) z + cosineWave (0,1) z/8
       - cosineWave (2,1) z/16 - cosineWave (2,-1) z/16 := by
  simp [profilePolynomial,synth,modes,cosineWave]
  ring

theorem character_real_coordinates (k : Freq) (x y : ℝ) :
    character k ((x:Period),(y:Period)) =
      Complex.exp ((((k.1:ℝ)*x+(k.2:ℝ)*y:ℝ):ℂ)*Complex.I) := by
  simp only [character,fourier_coe_apply,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_intCast,Complex.ofReal_ofNat]
  rw [← Complex.exp_add]
  congr 1
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp


theorem cosineWave_eval (k : Freq) (x y : ℝ) :
    cosineWave k ((x:Period),(y:Period)) = (Real.cos ((k.1:ℝ)*x+(k.2:ℝ)*y) : ℂ) := by
  rw [cosineWave,character_real_coordinates,character_real_coordinates,Complex.ofReal_cos]
  simp only [Prod.fst_neg,Prod.snd_neg,Int.cast_neg,neg_mul,← neg_add,Complex.ofReal_neg,neg_mul]
  rw [Complex.cos]
  ring

theorem profile_matches_cos (x y : ℝ) : profilePolynomial ((x:Period),(y:Period)) =
    ((Real.cos x + (1-Real.cos (2*x))*Real.cos y/8 : ℝ) : ℂ) := by
  rw [wave_sum]
  simp only [cosineWave_eval]
  norm_num [Real.cos_add,Real.cos_sub,Real.cos_neg,Real.sin_neg]
  ring

theorem profile_matches_sine (x y : ℝ) : profilePolynomial ((x:Period),(y:Period)) =
    (sineRoof (x+Real.pi/2) (y+Real.pi/2) : ℂ) := by
  rw [profile_matches_cos]
  congr 1
  unfold sineRoof
  rw [show 2*(x+Real.pi/2)=2*x+Real.pi by ring]
  simp [Real.sin_add_pi_div_two,sub_eq_add_neg]
end WolffQuartic
