import ApvNissewaard.H5.Gemeenschappelijk
import ApvNissewaard.H1.Algemeen
import wetgeving.WetboekVanStrafrecht.Boek3.Overtredingen

/-! # Vuur stoken en incidentele asverstrooiing (5:34–5:37) -/

namespace Apv.H5

/-- APV 5:34 lid 2. -/
inductive Vuurgebruik where
  | verlichting | sfeervuur | kokenBakkenBraden | overig
  deriving DecidableEq, Repr

/-- APV 5:34 leden 1–3 en 5. Inrichting volgt de Wet milieubeheer op 31 december
2023. De laatste drie velden over regelgeving geven aan of die in de situatie voorziet. -/
structure Art5_34_Situatie where
  openlucht : Bool
  buitenHistorischeInrichting : Bool
  afvalVerbranden : Bool
  anderszinsVuurAanleggenStokenOfHebben : Bool
  gebruik : Vuurgebruik
  gevaarOverlastOfHinder : Bool
  ontheffing : Bool
  /-- Lid 5: de feiten voor art. 429 onder 1° Sr (vuur bij gebouwen of goederen). -/
  strafrecht429Onder1 : Wetgeving.WetboekVanStrafrecht.Art429_Onder1
  /-- Lid 5: de feiten voor art. 429 onder 3° Sr (gevaar voor natuurbrand). -/
  strafrecht429Onder3 : Wetgeving.WetboekVanStrafrecht.Art429_Onder3
  zuidHollandseOmgevingsverordening : Bool

/-- APV 5:34 lid 2. De tekst noemt de afvalvoorwaarde uitdrukkelijk bij sfeervuren. -/
def art5_34_lid2_uitgezonderd (s : Art5_34_Situatie) : Bool :=
  !s.gevaarOverlastOfHinder &&
    (s.gebruik == .verlichting || (s.gebruik == .sfeervuur && !s.afvalVerbranden) ||
      s.gebruik == .kokenBakkenBraden)

/-- APV 5:34 lid 3. -/
def art5_34_lid3_ontheffingsorgaan : Bestuursorgaan := .college

/-- APV 5:34 lid 4. De bescherming van flora en fauna is een aanvullende,
discretionaire weigeringsgrond. -/
def art5_34_lid4_magWeigeren (a : Aanvraag) (o : H1.Art1_8_Oordeel)
    (beschermingFloraEnFauna : Bool) : Prop :=
  beschermingFloraEnFauna = true ∨ H1.Art1_8_Grond a o

/-- APV 5:34 leden 1–3 en 5. -/
def art5_34_overtreding (s : Art5_34_Situatie) : Bool :=
  s.openlucht &&
    ((s.afvalVerbranden && s.buitenHistorischeInrichting) || s.anderszinsVuurAanleggenStokenOfHebben) &&
    !art5_34_lid2_uitgezonderd s && !s.ontheffing &&
    !(Wetgeving.WetboekVanStrafrecht.art429_onder1_vervuld s.strafrecht429Onder1 ||
      Wetgeving.WetboekVanStrafrecht.art429_onder3_vervuld s.strafrecht429Onder3 ||
      s.zuidHollandseOmgevingsverordening)

/-- APV 5:34 lid 5: wie door gebrek aan omzichtigheid gevaar voor bos-, heide- of grasbrand
doet ontstaan, valt onder art. 429 onder 3° Sr; dan geldt het APV-verbod niet. -/
theorem art5_34_wijkt_voor_429_onder3 (s : Art5_34_Situatie)
    (h : s.strafrecht429Onder3 = ⟨true, true⟩) : art5_34_overtreding s = false := by
  simp [art5_34_overtreding, h, Wetgeving.WetboekVanStrafrecht.art429_onder3_vervuld]

/-- APV 5:35. De definitie betreft as in de zin van de Wet op de lijkbezorging
en een door de overledene of de nabestaanden gewenste plek. -/
structure Art5_35_Verstrooiing where
  verstrooitAsVolgensWet : Bool
  plekGewenstDoorOverledeneOfNabestaanden : Bool
  permanentBestemdTerrein : Bool

/-- APV 5:35. -/
def art5_35_incidenteel (s : Art5_35_Verstrooiing) : Bool :=
  s.verstrooitAsVolgensWet && s.plekGewenstDoorOverledeneOfNabestaanden &&
    !s.permanentBestemdTerrein

/-- APV 5:36 lid 1. Verharding voor onderdeel a is een feit over de strooiplek. -/
structure Art5_36_Plaats where
  plaats : H1.Plaats
  verhard : Bool
  gemeentelijkeBegraafplaats : Bool
  crematoriumterrein : Bool
  speelplek : Bool

/-- APV 5:36 lid 1 onder a–c. -/
def art5_36_lid1_verbodenPlaats (p : Art5_36_Plaats) : Bool :=
  (p.verhard && decide (H1.art1_1_openbarePlaats p.plaats)) ||
    p.gemeentelijkeBegraafplaats || p.crematoriumterrein || p.speelplek

/-- APV 5:36 lid 2. Alleen andere plaatsen kunnen voor een bepaalde, niet-lege termijn
worden aangewezen. -/
def art5_36_lid2_magVerbieden (orgaan : Bestuursorgaan) (p : Art5_36_Plaats)
    (begin einde : Dag) : Bool :=
  orgaan == .college && !art5_36_lid1_verbodenPlaats p && decide (begin < einde)

/-- APV 5:36 lid 3. Het verzoek komt van de nabestaande die voor de asbus zorgt. -/
def art5_36_lid3_magOntheffen (orgaan : Bestuursorgaan) (p : Art5_36_Plaats)
    (verzoekZorgdragendeNabestaande bijzondereOmstandigheden : Bool) : Bool :=
  orgaan == .college && art5_36_lid1_verbodenPlaats p &&
    !p.gemeentelijkeBegraafplaats && !p.crematoriumterrein &&
    verzoekZorgdragendeNabestaande && bijzondereOmstandigheden

/-- APV 5:36 leden 1–3. Het eventuele collegebesluit uit lid 2 betreft deze plek en
werkt gedurende het halfopen tijdvak van de genoemde dagen. -/
def art5_36_overtreding (s : Art5_35_Verstrooiing) (p : Art5_36_Plaats)
    (dag : Dag) (tijdelijkVerbod : Option (Dag × Dag)) (ontheffing : Bool) : Bool :=
  art5_35_incidenteel s &&
    (if art5_36_lid1_verbodenPlaats p then
      p.gemeentelijkeBegraafplaats || p.crematoriumterrein || !ontheffing
    else
      match tijdelijkVerbod with
      | some (begin, einde) => decide (begin ≤ dag ∧ dag < einde)
      | none => false)

/-- APV 5:36 lid 4. -/
def art5_36_lid4_fictie : FictieveBeschikking := .vanToepassing

/-- APV 5:37. Hinder of overlast voor derden door de verstrooiing vormt een zelfstandig verbod. -/
def art5_37_overtreding (s : Art5_35_Verstrooiing) (hinderOfOverlastDerden : Bool) : Bool :=
  art5_35_incidenteel s && hinderOfOverlastDerden

example : art5_36_overtreding ⟨true, true, false⟩ ⟨{}, false, true, false, true⟩
    5 none true = true := by decide

example : art5_36_overtreding ⟨true, true, false⟩ ⟨{}, false, false, false, false⟩
    5 (some (5, 6)) true = true := by decide

end Apv.H5
