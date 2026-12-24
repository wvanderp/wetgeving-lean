import Basis.Verwijzing
import Wetgeving.Rijk.Gemeentewet.H01.Gemeentebestuur
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Termijnen

/-!
# Gemeentewet, Titel III hoofdstuk VIII: algemene bepalingen (art. 108, 121, 125, 145)

Bron: BWBR0005416, toestand 31 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>

De APV gebruikt dit hoofdstuk zo:

* art. 108 en 121 dragen de verordenende bevoegdheid naast hogere regelgeving (toelichting bij
  APV 4:7 en de aanvullende verkeersregels);
* art. 125 wijst het orgaan aan dat bestuursdwang oplegt (APV 6:2–6:3, toelichting);
* art. 145 maakt de Algemene termijnenwet van toepassing op de termijnen van de APV
  (APV 1:2, 4:2 lid 4, 4:3, 5:13 lid 3 c en 5:24 lid 2).
-/

namespace Wetgeving.Gemeentewet

/-! ## Art. 108: autonomie en medebewind -/

/-- Art. 108 leden 1 en 2: een bevoegdheid van het gemeentebestuur is autonoom (regeling en
bestuur van de eigen huishouding, lid 1) of medebewind (gevorderd bij of krachtens een andere
wet, lid 2). -/
@[artikel "108"]
inductive Art108_Bevoegdheid where
  | autonomie
  | medebewind
  deriving DecidableEq, Repr

/-- Art. 108 lid 2: aanwijzingen geven aan, of beslissingen opleggen aan of in de plaats van,
het gemeentebestuur kan alleen in medebewind, en alleen als de bevoegdheid daartoe bij de wet
of krachtens de wet bij provinciale verordening is toegekend. -/
@[artikel "108" 2]
def art108_lid2_aanwijzingMogelijk (b : Art108_Bevoegdheid) (bijWetOfProvincialeVerordening : Bool) :
    Bool :=
  b == .medebewind && bijWetOfProvincialeVerordening

/-- In de autonome huishouding kan het gemeentebestuur geen aanwijzingen krijgen. -/
theorem art108_autonomieZonderAanwijzing (t : Bool) :
    art108_lid2_aanwijzingMogelijk .autonomie t = false := rfl

/-! ## Art. 121: aanvullende verordeningen -/

/-- Art. 121: de bevoegdheid om verordeningen te maken blijft bestaan voor een onderwerp waarin
een wet, AMvB of provinciale verordening voorziet, "voor zover de verordeningen met die wetten,
algemene maatregelen van bestuur en provinciale verordeningen niet in strijd zijn". Of een
hogere regeling in het onderwerp voorziet, doet er dus niet toe; alleen strijd telt. Strijd is
een open norm (invoer). -/
@[artikel "121"]
def art121_verordeningToegestaan (_hogereRegelingVoorziet inStrijdMetHogereRegeling : Bool) :
    Bool :=
  !inStrijdMetHogereRegeling

/-- Art. 121: dat een hogere regeling in het onderwerp voorziet, maakt de verordening niet
onbevoegd. -/
theorem art121_voorzienNietBeslissend (v : Bool) :
    art121_verordeningToegestaan v false = true := rfl

/-- Art. 121: een verordening die met hogere regelgeving in strijd is, is niet toegestaan. -/
theorem art121_strijd (v : Bool) : art121_verordeningToegestaan v true = false := rfl

/-! ## Art. 125: bestuursdwang -/

/-- Art. 125 lid 1: het gemeentebestuur is bevoegd een last onder bestuursdwang op te leggen.
Lid 2 en 3 wijzen het orgaan aan naar het orgaan dat de te handhaven regels uitvoert: de
burgemeester bij regels die hij uitvoert (lid 3), anders het college (lid 2). -/
@[artikel "125" 1, artikel "125" 2, artikel "125" 3]
def art125_bestuursdwangOrgaan (uitvoerderVanDeRegels : Orgaan) : Orgaan :=
  match uitvoerderVanDeRegels with
  | .burgemeester => .burgemeester
  | _ => .college

/-- De raad legt nooit zelf een last onder bestuursdwang op. -/
theorem art125_nooitRaad (u : Orgaan) : art125_bestuursdwangOrgaan u ≠ .raad := by
  cases u <;> decide

/-- Art. 125 lid 4: een bestuurscommissie heeft de bevoegdheid tot bestuursdwang, en tot het
machtigen tot binnentreden van een woning, alleen als die uitdrukkelijk is overgedragen. -/
@[artikel "125" 4]
def art125_lid4_bestuurscommissieBevoegd (uitdrukkelijkOvergedragen : Bool) : Bool :=
  uitdrukkelijkOvergedragen

/-! ## Art. 145: termijnen in gemeentelijke verordeningen -/

/-- Art. 145: op termijnen in een gemeentelijke verordening zijn art. 1–4 van de Algemene
termijnenwet van overeenkomstige toepassing, tenzij de verordening anders bepaalt. Of de
termijn binnen de Atw valt, beslist art. 4 Atw (duur en onderwerp). Art. 5 Atw (AMvB's) wordt
niet van toepassing verklaard. -/
@[artikel "145"]
def art145_atwVanToepassing (verordeningBepaaltAnders : Bool)
    (duur : AlgemeneTermijnenwet.Termijnduur) (onderwerp : AlgemeneTermijnenwet.Onderwerp) : Bool :=
  !verordeningBepaaltAnders && !AlgemeneTermijnenwet.art4_uitgesloten duur onderwerp

/-- Art. 145: de artikelen van de Atw die doorwerken. -/
@[artikel "145"]
def art145_atwArtikelen : List Nat := [1, 2, 3, 4]

/-- Een termijn van acht weken (APV 1:2 lid 1, ook verlengd met acht weken: APV 1:2 lid 2)
valt onder de Atw, zolang de APV niet anders bepaalt. -/
theorem art145_achtWeken :
    art145_atwVanToepassing false (.weken 8) .overig = true ∧
    art145_atwVanToepassing false (.weken 12) .overig = true := by decide

/-- Een termijn van meer dan twaalf weken, of een termijn in uren, valt erbuiten (art. 4
onder a Atw). -/
theorem art145_buitenAtw :
    art145_atwVanToepassing false (.weken 13) .overig = false ∧
    art145_atwVanToepassing false (.uren 24) .overig = false := by decide

/-- Een afwijkende bepaling in de verordening gaat voor. -/
theorem art145_verordeningGaatVoor (d : AlgemeneTermijnenwet.Termijnduur)
    (o : AlgemeneTermijnenwet.Onderwerp) : art145_atwVanToepassing true d o = false := rfl

end Wetgeving.Gemeentewet
