import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.OntbindingEnVereffening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Kapitaalvennootschap

/-!
# Burgerlijk Wetboek Boek 2: gevolgen van verbod en ontbinding voor bestuurders en aandeelhouders (art. 2:20a en 2:22a)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het bestuursverbod na een verbodenverklaring (art. 2:20a) -/

/-- Iemand bij een verboden verklaarde rechtspersoon. -/
@[artikel "2:20a" 1, artikel "2:20a" 2]
structure BestuurderVanVerbodene where
  /-- Hij was bestuurder. -/
  bestuurder : Bool
  /-- Hij heeft "het beleid van de rechtspersoon … bepaald of mede … bepaald, als ware hij bestuurder". -/
  bepaaldeBeleid : Bool := false
  /-- De dag waarop de verbodenverklaring in kracht van gewijsde ging. -/
  verbodOnherroepelijk : Option Dag
  /-- Hem kan "geen ernstig verwijt" worden gemaakt (oordeel van de rechter). -/
  geenErnstigVerwijt : Bool := false
  /-- De duur die de rechter bepaalde; onder de drie jaar komt hij niet. -/
  jaren : Nat := 3
  deriving DecidableEq, Repr

/-- Art. 2:20a lid 1 en 2: hij kan op deze dag "geen bestuurder of commissaris van enige rechtspersoon zijn of worden". -/
@[artikel "2:20a" 1, artikel "2:20a" 2]
def BestuurderVanVerbodene.uitgesloten (b : BestuurderVanVerbodene) (op : Dag) : Bool :=
  (b.bestuurder || b.bepaaldeBeleid) && !b.geenErnstigVerwijt &&
    b.verbodOnherroepelijk.any fun d => decide (d ≤ op) && decide (op ≤ Kalender.jarenLater d (max 3 b.jaren))

/-- Art. 2:20a lid 3: wat er met de onherroepelijke uitspraak gebeurt: de griffier biedt haar aan bij de Kamer van Koophandel, die de betrokkene zo nodig uitschrijft, en het
verbod komt in het handelsregister. Uitkomst: (aanbieden en registreren, uitschrijven). -/
@[artikel "2:20a" 3]
def art2_20a_lid3_register (uitspraakOnherroepelijk staatIngeschreven : Bool) : Bool × Bool := (uitspraakOnherroepelijk, uitspraakOnherroepelijk && staatIngeschreven)

vereist Faillissementswet art "106c" voor BestuurderVanVerbodene.uitgesloten omdat "art. 2:20a lid 4: de behandeling van een bestuursverbod, van overeenkomstige toepassing"
vereist Handelsregisterwet2007 art "29" voor art2_20a_lid3_register omdat "art. 2:20a lid 3: uitschrijving en registratie van het bestuursverbod"

/-- **Wie achter de schermen de leiding had, ontkomt niet**, en een kortere duur dan drie jaar bestaat niet. Zolang nog beroep openstaat, geldt het verbod niet, en zonder ernstig
verwijt nooit. -/
theorem art2_20a_minstensDrieJaar (d j : Nat) (v : Bool) : let b : BestuurderVanVerbodene := { bestuurder := false, bepaaldeBeleid := true, verbodOnherroepelijk := some d, jaren := j }
    b.uitgesloten (Kalender.jarenLater d 3) = decide (d ≤ Kalender.jarenLater d 3 ∧ Kalender.jarenLater d 3 ≤ Kalender.jarenLater d (max 3 j)) ∧
    ({ b with verbodOnherroepelijk := none, geenErnstigVerwijt := v } : BestuurderVanVerbodene).uitgesloten d = false ∧
    ({ b with geenErnstigVerwijt := true } : BestuurderVanVerbodene).uitgesloten d = false ∧ (art2_20a_lid3_register false true) = (false, false) := by
  simp [BestuurderVanVerbodene.uitgesloten, art2_20a_lid3_register, Bool.decide_and]

/-- **De laatste dag van het verbod is de dag drie jaar later.** Na een verbod op 1 maart 2026 kan hij op 2 maart 2029 weer beginnen, behalve als de rechter vijf jaar oplegde.
Het verbod volgt op een verbodenverklaring van art. 2:20 lid 1. -/
theorem art2_20a_einde : let w : Werkzaamheid := { bedreigtRechtsstaat := true }
    let b : BestuurderVanVerbodene := { bestuurder := true, verbodOnherroepelijk := if art2_20_lid1_verbieden true w then some (Datum.nr ⟨2026, 3, 1⟩) else none }
    b.uitgesloten (Datum.nr ⟨2029, 3, 1⟩) = true ∧ b.uitgesloten (Datum.nr ⟨2029, 3, 2⟩) = false ∧ b.uitgesloten (Datum.nr ⟨2026, 2, 28⟩) = false ∧
    ({ b with jaren := 5 } : BestuurderVanVerbodene).uitgesloten (Datum.nr ⟨2029, 3, 2⟩) = true ∧
    ({ b with jaren := 1 } : BestuurderVanVerbodene).uitgesloten (Datum.nr ⟨2029, 3, 1⟩) = true ∧
    ({ b with bestuurder := false } : BestuurderVanVerbodene).uitgesloten (Datum.nr ⟨2027, 3, 1⟩) = false := by decide +kernel

/-! ## Aandelen bevriezen voor de ontbinding (art. 2:22a) -/

/-- Een bevel dat aandeelhouders "de bevoegdheid tot het vervreemden, verpanden of met vruchtgebruik belasten van aandelen" ontzegt. -/
@[artikel "2:22a" 1, artikel "2:22a" 2]
structure Aandelenbevel where
  vorm : Rechtsvorm
  /-- Gevraagd door het openbaar ministerie, voor of bij zijn verzoek tot ontbinding. -/
  opVerzoekOM : Bool := true
  gegevenOp : Dag
  /-- Lid 2: de laatste dag waarop het verzoek tot ontbinding moet zijn ingesteld. -/
  verzoekUiterlijk : Dag
  verzoekIngesteld : Option Dag := none
  /-- De dag waarop de uitspraak op dat verzoek in kracht van gewijsde ging. -/
  uitspraakOnherroepelijk : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 2:22a lid 1 en 2: het bevel geldt op deze dag. Stelt het openbaar ministerie het verzoek niet op tijd in, dan vervalt het. -/
@[artikel "2:22a" 1, artikel "2:22a" 2]
def Aandelenbevel.geldt (b : Aandelenbevel) (op : Dag) : Bool :=
  [Rechtsvorm.naamlozeVennootschap, .beslotenVennootschap].contains b.vorm && b.opVerzoekOM && decide (b.gegevenOp ≤ op) &&
    b.uitspraakOnherroepelijk.all (op < ·) && (decide (op ≤ b.verzoekUiterlijk) || b.verzoekIngesteld.any (· ≤ b.verzoekUiterlijk))

/-- Wat iemand met een aandeel wil doen. -/
@[artikel "2:22a" 1]
inductive Aandelenhandeling where
  | vervreemden | verpanden | vruchtgebruik
  /-- Bijvoorbeeld stemmen of dividend ontvangen. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 2:22a lid 1: de handeling is de aandeelhouder ontzegd. -/
@[artikel "2:22a" 1]
def Aandelenbevel.verbiedt (b : Aandelenbevel) (op : Dag) (h : Aandelenhandeling) : Bool := b.geldt op && h != .andere

/-- Hoe een aandeelhouder tegen het bevel opkomt. -/
@[artikel "2:22a" 2, artikel "2:22a" 4]
inductive Aandelenbevelverweer where
  | hogerBeroep
  /-- `wilOverdragen`: hij voert alleen aan dat hij zijn aandelen wil overdragen. -/
  | verzet (op : Dag) (wilOverdragen : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:22a lid 2 en 4: het verweer kan worden behandeld. Tegen de beschikking staat geen hogere voorziening open, wel verzet binnen acht dagen na de betekening. -/
@[artikel "2:22a" 2, artikel "2:22a" 4]
def Aandelenbevelverweer.mogelijk (betekend : Dag) : Aandelenbevelverweer → Bool
  | .hogerBeroep => false
  | .verzet op wilOverdragen => binnenTermijn betekend (.dagen 8) (some op) && !wilOverdragen

/-- Art. 2:22a lid 4: verzet schorst het bevel niet; alleen de voorzieningenrechter kan dat in kort geding doen. -/
@[artikel "2:22a" 4]
def art2_22a_lid4_geschorst (_verzetGedaan kortGedingSchorst : Bool) : Bool := kortGedingSchorst

/-- Art. 2:22a lid 3 en 5: wat er op papier moet gebeuren: de beschikking onverwijld betekend aan aandeelhouders en vennootschap en ingeschreven in het handelsregister, en het
verzoek tot ontbinding binnen acht dagen na het instellen betekend aan de aandeelhouder. -/
@[artikel "2:22a" 3, artikel "2:22a" 5]
def Aandelenbevel.bekendgemaakt (b : Aandelenbevel) (betekendAanBeiden ingeschreven : Bool) (verzoekBetekend : Option Dag) : Bool :=
  betekendAanBeiden && ingeschreven && b.verzoekIngesteld.all fun i => binnenTermijn i (.dagen 8) verzoekBetekend

/-- **De aandeelhouder mag blijven stemmen maar niet verkopen, en dat hij wil verkopen is geen argument.** Laat het openbaar ministerie zijn termijn lopen, dan is het bevel weg. Voor
een stichting bestaat het niet: die heeft geen aandelen. -/
theorem art2_22a_bevel : let d := Datum.nr ⟨2026, 9, 1⟩
    let b : Aandelenbevel := { vorm := .naamlozeVennootschap, gegevenOp := d, verzoekUiterlijk := d + 14 }
    b.verbiedt (d + 14) .vervreemden = true ∧ b.verbiedt (d + 14) .andere = false ∧ b.geldt (d + 15) = false ∧
    ({ b with verzoekIngesteld := some (d + 14) } : Aandelenbevel).geldt (d + 100) = true ∧ ({ b with verzoekIngesteld := some (d + 15) } : Aandelenbevel).geldt (d + 100) = false ∧
    ({ b with verzoekIngesteld := some d, uitspraakOnherroepelijk := some (d + 90) } : Aandelenbevel).geldt (d + 90) = false ∧
    ({ b with vorm := .stichting } : Aandelenbevel).geldt d = false ∧ b.geldt (d - 1) = false ∧
    (Aandelenbevelverweer.verzet (d + 8) false).mogelijk d = true ∧ (Aandelenbevelverweer.verzet (d + 9) false).mogelijk d = false ∧
    (Aandelenbevelverweer.verzet (d + 1) true).mogelijk d = false ∧ Aandelenbevelverweer.hogerBeroep.mogelijk d = false ∧
    art2_22a_lid4_geschorst true false = false ∧
    ({ b with verzoekIngesteld := some d } : Aandelenbevel).bekendgemaakt true true (some (d + 9)) = false ∧
    ({ b with verzoekIngesteld := some d } : Aandelenbevel).bekendgemaakt true true (some (d + 8)) = true ∧ b.bekendgemaakt true false none = false := by decide +kernel

/-- **Het bevel werkt op de dag zelf**, en zolang het verzoek tot ontbinding nog niet is ingesteld, valt er nog niets aan de aandeelhouder te betekenen. -/
theorem art2_22a_eersteDag : let d := Datum.nr ⟨2026, 9, 1⟩
    let b : Aandelenbevel := { vorm := .beslotenVennootschap, gegevenOp := d, verzoekUiterlijk := d + 14 }
    b.geldt d = true ∧ b.bekendgemaakt true true none = true ∧ b.bekendgemaakt false true none = false ∧ ({ b with opVerzoekOM := false } : Aandelenbevel).geldt d = false := by decide +kernel

/-! ## Tijdens het geding (art. 2:20a lid 4) -/

/-- Art. 2:20a lid 4 met art. 106c lid 3–5 van de Faillissementswet: wat de rechtbank bij een verzoek tot verbodenverklaring met een bestuurder van andere rechtspersonen kan doen. Uitkomst: (schorsen, tijdelijk iemand
aanstellen). Schorsen kan op verzoek van het openbaar ministerie, zolang het geding duurt; een tijdelijke bestuurder kan daarbij, of als het verbod een rechtspersoon zonder bestuurder of commissaris laat. -/
@[artikel "2:20a" 4]
def art2_20a_lid4_maatregelen (gedingLoopt verzoekOM zonderBestuurderDoorVerbod : Bool) : Bool × Bool :=
  let schorsen := gedingLoopt && verzoekOM
  (schorsen, schorsen || zonderBestuurderDoorVerbod)

/-- **De andere bedrijven van een verdachte bestuurder komen niet zonder leiding te zitten.** Na het geding is een schorsing voorbij, maar een vervanger kan er nog komen. -/
theorem art2_20a_lid4_vervanger : art2_20a_lid4_maatregelen true true false = (true, true) ∧ art2_20a_lid4_maatregelen false true false = (false, false) ∧ art2_20a_lid4_maatregelen false false true = (false, true) ∧
    art2_20a_lid4_maatregelen true false false = (false, false) := by decide

end Wetgeving.BurgerlijkWetboek
