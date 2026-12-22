import SingularFlagsGradient

noncomputable section
namespace TwoMarked.SingularFlags
open Matrix Orbit QuarticGap

variable {K : Type} [CommRing K]


set_option maxHeartbeats 2500000

theorem minor_1 (f : Q K) :
    (grad f).b ^ 2 - (grad f).a * (grad f).c =
      disc f * (768*f.a*f.c*f.e^2 - 288*f.a*f.d^2*f.e - 432*f.b^2*f.e^2
      + 240*f.b*f.c*f.d*f.e - 36*f.b*f.d^3 - 64*f.c^3*f.e
      + 12*f.c^2*f.d^2) := by
  simp only [grad, disc]
  ring

theorem minor_2 (f : Q K) :
    (grad f).b * (grad f).c - (grad f).a * (grad f).d =
      disc f * (576*f.a*f.b*f.e^2 - 672*f.a*f.c*f.d*f.e + 216*f.a*f.d^3
      + 72*f.b^2*f.d*f.e + 48*f.b*f.c^2*f.e - 48*f.b*f.c*f.d^2
      + 8*f.c^3*f.d) := by
  simp only [grad, disc]
  ring

theorem minor_3 (f : Q K) :
    (grad f).d ^ 2 - (grad f).c * (grad f).e =
      disc f * (768*f.a^2*f.c*f.e - 432*f.a^2*f.d^2 - 288*f.a*f.b^2*f.e
      + 240*f.a*f.b*f.c*f.d - 64*f.a*f.c^3 - 36*f.b^3*f.d
      + 12*f.b^2*f.c^2) := by
  simp only [grad, disc]
  ring

theorem minor_4 (f : Q K) :
    (grad f).c ^ 2 - (grad f).b * (grad f).d =
      disc f * (-144*f.a*f.b*f.d*f.e + 256*f.a*f.c^2*f.e - 72*f.a*f.c*f.d^2
      - 72*f.b^2*f.c*f.e + 36*f.b^2*f.d^2 - 4*f.b*f.c^2*f.d) := by
  simp only [grad, disc]
  ring

theorem euler_x (f : Q K) :
    4*f.a*(grad f).a + 3*f.b*(grad f).b + 2*f.c*(grad f).c + f.d*(grad f).d = 12 * disc f := by
  simp only [grad, disc]
  ring

theorem polar_y (f : Q K) :
    f.b*(grad f).a + 2*f.c*(grad f).b + 3*f.d*(grad f).c + 4*f.e*(grad f).d = 0 := by
  simp only [grad]
  ring

theorem euler_y (f : Q K) :
    4*f.e*(grad f).e + 3*f.d*(grad f).d + 2*f.c*(grad f).c + f.b*(grad f).b = 12 * disc f := by
  simp only [grad, disc]
  ring

theorem polar_x (f : Q K) :
    f.d*(grad f).e + 2*f.c*(grad f).d + 3*f.b*(grad f).c + 4*f.a*(grad f).b = 0 := by
  simp only [grad]
  ring

end TwoMarked.SingularFlags

#print axioms TwoMarked.SingularFlags.minor_1
