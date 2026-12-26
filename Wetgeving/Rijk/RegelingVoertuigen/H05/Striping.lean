import Wetgeving.Rijk.RegelingOptischeEnGeluidssignalen2009.H01.Hulpverleningsdiensten

/-!
# Regeling voertuigen, art. 5.2.51a en 5.3.51a: striping op auto's met zwaailicht

Bron: BWBR0025798, toestand 1 juli 2026. <https://wetten.overheid.nl/BWBR0025798/2026-07-01>

Een auto van een hulpverleningsdienst moet door striping herkenbaar zijn. Art. 5.2.51a gaat over personenauto's, art. 5.3.51a over
bedrijfsauto's. Lid 2 zondert onopvallende politietaken uit, en sinds 1 juli 2026 ook het Team Bijzondere Bijstand van de Douane.
-/

namespace Wetgeving.RegelingVoertuigen

open RegelingOptischeEnGeluidssignalen2009 (Dienst art29_dienst art5_lid1_herkenbaarGenoeg)

/-- Personenauto of bedrijfsauto, zoals een bestelbus. Een voertuig is nooit beide. -/
@[artikel "5.2.51a", artikel "5.3.51a"]
inductive Autosoort where
  | personenauto
  | bedrijfsauto
  deriving DecidableEq, Repr

/-- Waarvoor de auto nu wordt ingezet. -/
@[artikel "5.2.51a" 2, artikel "5.3.51a" 2]
inductive Inzet where
  | onopvallendePolitietaak
  | teamBijzondereBijstandDouane
  | gewoon
  deriving DecidableEq, Repr

/-- Lid 2 van beide artikelen, dat sinds 1 juli 2026 gelijk luidt: "Het eerste lid is niet van toepassing op personenauto's gedurende hun
inzet voor onopvallende politietaken en hun inzet voor de taken van het Team Bijzondere Bijstand van de Douane". -/
@[artikel "5.2.51a" 2, artikel "5.3.51a" 2]
def lid2_uitgezonderd (a : Autosoort) (i : Inzet) : Bool := a == .personenauto && i != .gewoon

/-- Art. 5.2.51a en 5.3.51a lid 1, met lid 2 naar de letter: striping is verplicht. Dat geldt voor elke dienst van art. 29 lid 1 RVV
1990. -/
@[artikel "5.2.51a" 1, artikel "5.3.51a" 1]
def stripingVerplicht (a : Autosoort) (d : RVV1990.Art29_Dienst) (i : Inzet) : Bool :=
  RVV1990.art29_lid1_dienst d && !lid2_uitgezonderd a i

/-- **Een onopvallende politiebus moet nu striping hebben.** Lid 2 van art. 5.3.51a noemt personenauto's, terwijl het artikel over
bedrijfsauto's gaat. De uitzondering treft daardoor geen enkele bedrijfsauto. Tot 1 juli 2026 stond er "bedrijfsauto's". -/
theorem art5_3_51a_uitzonderingLeeg (d : RVV1990.Art29_Dienst) (i : Inzet) (h : RVV1990.art29_lid1_dienst d = true) :
    stripingVerplicht .bedrijfsauto d i = true ∧ stripingVerplicht .personenauto d .onopvallendePolitietaak = false := by
  cases i <;> simp [stripingVerplicht, lid2_uitgezonderd, h]

/-- **De twee regelingen botsen voor een bestelbus van de Douane.** De Regeling optische en geluidssignalen 2009 laat het team
onherkenbaar rijden; art. 5.3.51a eist striping. In een personenauto gaat het wel goed. -/
theorem art5_3_51a_botstMetSignalenregeling :
    let d := Dienst.teamBijzondereBijstandDouane
    art5_lid1_herkenbaarGenoeg d false 0 = true ∧
      stripingVerplicht .bedrijfsauto (art29_dienst d) .teamBijzondereBijstandDouane = true ∧
      stripingVerplicht .personenauto (art29_dienst d) .teamBijzondereBijstandDouane = false := by decide

/-- Een embleem alleen is niet genoeg: ook andere aangewezen diensten, zoals Rijkswaterstaat, hebben op een gewone rit striping nodig. -/
theorem art5_2_51a_embleemNietGenoeg :
    art5_lid1_herkenbaarGenoeg .rijkswaterstaat true 314 = true ∧
      stripingVerplicht .personenauto (art29_dienst .rijkswaterstaat) .gewoon = true := by decide

end Wetgeving.RegelingVoertuigen
