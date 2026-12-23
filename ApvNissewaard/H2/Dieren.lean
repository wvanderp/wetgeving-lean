import ApvNissewaard.H2.Lokaal
import ApvNissewaard.H1.Algemeen

namespace Apv.H2

open Wetgeving

/-- APV 2:57: drie afzonderlijke verboden, met een verschillende reikwijdte van de uitzonderingen. -/
def art2_57_verboden (p : Plaats) (eigenaarOfHouder laatVerblijvenOfLopen speelplekOfAangewezen
    aangelijnd identificatie uitloopplaats begeleidOfGekwalificeerdeOpleiding : Prop) : Prop :=
  eigenaarOfHouder ∧ laatVerblijvenOfLopen ∧
    ((speelplekOfAangewezen ∧ ¬ begeleidOfGekwalificeerdeOpleiding) ∨
      (p.bebouwdeKom ∧ p.weg ∧ ¬ (aangelijnd ∨ uitloopplaats ∨ begeleidOfGekwalificeerdeOpleiding)) ∨
      (p.openbaar ∧ ¬ identificatie))

/-- APV 2:58: onmiddellijk verwijderen met twee uitzonderingen. -/
def art2_58_verwijderplicht (metHondOpOpenbarePlaats hulpHondBegeleidt aangewezenPlaats : Prop) : Prop :=
  overtreding metHondOpOpenbarePlaats (hulpHondBegeleidt ∨ aangewezenPlaats)

/-- APV 2:59 lid 1: bevoegdheid van de burgemeester en ruimtelijke begrenzing. -/
def art2_59_lid1_kanOpleggen (gevaarlijkOfHinderlijk openbarePlaatsOfTerreinAnder : Prop) : Prop :=
  gevaarlijkOfHinderlijk ∧ openbarePlaatsOfTerreinAnder

/-- APV 2:59 leden 2–4: korte lijn, eisen aan de muilkorf en leesbare identificatie.
Lid 3 wordt letterlijk toegepast op beide soorten gebod. -/
def art2_59_nageleefd (aanlijngebod muilkorfgebod hondBedoeldInLid1 : Prop)
    (lijnlengte : Option Cm) (materiaal riem veiligeKorf geregistreerdeLeesbareChip : Prop) : Prop :=
  (aanlijngebod → ∃ n, lijnlengte = some n ∧ n ≤ 150) ∧
    (aanlijngebod ∨ muilkorfgebod → materiaal ∧ riem ∧ veiligeKorf) ∧
    (hondBedoeldInLid1 → geregistreerdeLeesbareChip)

/-- APV 2:60: het aanwijzingsbesluit bepaalt per onderdeel het toepasselijke verbod.
De ontheffing moet het geschonden onderdeel dekken. -/
def art2_60_verboden (plaatsEnDierAangewezen historischeWmInrichting aanwezig
    aanwezigheidVerboden inStrijdMetRegels groterDanMaximum voert voerverbod
    toepasselijkeOntheffing : Prop) : Prop :=
  overtreding (plaatsEnDierAangewezen ∧ ¬ historischeWmInrichting ∧
    ((aanwezig ∧ (aanwezigheidVerboden ∨ inStrijdMetRegels ∨ groterDanMaximum)) ∨
      (voert ∧ voerverbod))) toepasselijkeOntheffing

/-- APV 2:60 lid 2: ontheffing voor de rechthebbende op een onroerende zaak ter plaatse. -/
def art2_60_lid2_kanOntheffen (rechthebbendeAangewezenOnroerendeZaak : Prop) : Prop :=
  rechthebbendeAangewezenOnroerendeZaak

/-- APV 2:62: de rechthebbende moet beletten dat het vee de weg bereikt. -/
def art2_62_maatregelplicht (rechthebbende genoemdVee weilandOfTerrein deugdelijkeVeekering : Prop) :
    Prop :=
  rechthebbende ∧ genoemdVee ∧ weilandOfTerrein ∧ ¬ deugdelijkeVeekering

/-- APV 2:63: schriftelijke mededeling van het college over hinder door uitvliegen. -/
def art2_63_verboden (rechthebbende laatUitvliegen schriftelijkHinderoordeelCollege : Prop) : Prop :=
  rechthebbende ∧ laatUitvliegen ∧ schriftelijkHinderoordeelCollege

/-- APV 2:64 leden 1–5: afzonderlijke uitzonderingen per afstandsverbod.
De hoogte moet ten minste twee meter én voldoende tegen laag vliegen zijn. -/
def art2_64_verboden (houdtBijen : Prop) (afstandGebouw afstandPlaats : Option Cm)
    (afscheiding : Option (Cm × Cm)) (hoogteVoldoende rechthebbendeGebouw
    gereguleerdeBeperkingengebiedactiviteit ontheffing : Prop) : Prop :=
  let beschermd := ∃ d h, afscheiding = some (d, h) ∧ d ≤ meter 6 ∧ meter 2 ≤ h ∧ hoogteVoldoende
  overtreding (houdtBijen ∧
    (((∃ d, afstandGebouw = some d ∧ d < meter 30) ∧ ¬ rechthebbendeGebouw) ∨
      ((∃ d, afstandPlaats = some d ∧ d < meter 30) ∧ ¬ gereguleerdeBeperkingengebiedactiviteit)))
    (beschermd ∨ ontheffing)

/-- APV 2:64 lid 6: positieve fictieve beschikking is van toepassing. -/
def art2_64_lid6_lexSilentioPositivo : Dienstenwet.Regeling := .welVanToepassing

/-- APV 2:64 lid 6, APV 1:2 en Awb 4:15 en 4:20b: de ontheffing van rechtswege
als er geen tijdig bekendgemaakt besluit is. -/
def art2_64_lid6_ontheffingVanRechtswege (ontvangen : Dag) (v : H1.Verdaging)
    (opschortingen : List Awb.Opschorting) (peildag : Dag) (bekendgemaakt : Option Dag) :
    Option Awb.BeschikkingVanRechtswege :=
  H1.art1_2_beschikkingVanRechtswege { soort := .ontheffing, ontvangen := ontvangen }
    v opschortingen { artikel := art2_64_lid6_lexSilentioPositivo } peildag bekendgemaakt

example : art2_64_lid6_ontheffingVanRechtswege 0 H1.geenVerdaging
    [.aanvulling 10 (some 14)] 59 none = none := by decide +kernel
example : (art2_64_lid6_ontheffingVanRechtswege 0 H1.geenVerdaging
    [.aanvulling 10 (some 14)] 60 none).map (·.inWerking) = some 62 := by decide +kernel

end Apv.H2
