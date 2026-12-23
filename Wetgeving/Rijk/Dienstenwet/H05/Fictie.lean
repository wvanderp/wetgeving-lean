import Basis.Verwijzing
import Wetgeving.Rijk.Dienstenwet.H01.Toepassing

/-!
# Dienstenwet, art. 28: vergunning van rechtswege, tenzij anders bepaald

Bron: BWBR0026759, toestand 1 juli 2021, geldend op 9 februari 2024.

Paragraaf 4.1.3.3 Awb geldt normaal alleen als een wettelijk voorschrift dat bepaalt (Awb 4:20a lid 1).
Bij dienstenvergunningen is het omgekeerd. De APV is een wettelijk voorschrift en kan dus afwijken.
-/

namespace Wetgeving.Dienstenwet

/-- Wat het bijzondere wettelijke voorschrift, zoals een APV-artikel, over paragraaf 4.1.3.3 Awb zegt. -/
inductive Regeling where
  | welVanToepassing
  | nietVanToepassing
  | zwijgt
  deriving DecidableEq, Repr

/-- **Koppelpunt voor elk APV-artikel met een vergunning of ontheffing** (`fictieVanToepassing` van
`Awb.art4_20b_beschikking`): art. 28 met Awb 4:20a lid 1. `uitvoeringEuVerordening`: lid 2. -/
@[artikel "28"]
def art28_fictieVanToepassing (dienstenvergunning uitvoeringEuVerordening : Bool) : Regeling → Bool
  | .welVanToepassing => true
  | .nietVanToepassing => false
  | .zwijgt => dienstenvergunning && !uitvoeringEuVerordening

/-- APV 5:18 (standplaats) en 5:23 (snuffelmarkt) zwijgen over paragraaf 4.1.3.3. Voor een dienst komt
de vergunning dan bij te laat beslissen van rechtswege tot stand; bij een niet-economische activiteit
niet. -/
theorem zwijgendArtikel_hangtAfVanDienst (d : Bool) :
    art28_fictieVanToepassing d false .zwijgt = d := by cases d <;> rfl

end Wetgeving.Dienstenwet
