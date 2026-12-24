import Wetgeving.Rijk.Gemeentewet.H09.Raad
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Boete
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Gemeentewet, hoofdstuk IX: de procedure bij de bestuurlijke boete overlast (art. 154b lid 2 en 5 en 154c–154n)

Bron: BWBR0005416, toestand 31 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>

Voor welke voorschriften en tot welk bedrag een boete mogelijk is, staat in `H09/Raad.lean` (art. 154b).
-/

namespace Wetgeving.Gemeentewet

/-- Art. 154b lid 2: kiest de raad voor de boete, dan voor alle overtredingen van lid 1. Een selectie maken kan niet. -/
@[artikel "154b" 2]
def art154b_lid2_boeteMogelijk (raadHeeftVerordening : Bool) (v : Art154b_Voorschrift) (strafbaarGesteld : Bool) : Bool :=
  raadHeeftVerordening && art154b_lid1_beboetbaar v strafbaarGesteld

/-- Art. 154b lid 5: in het driehoeksoverleg wordt afgestemd hoe politie en gemeentelijke handhavers overlast aanpakken. -/
@[artikel "154b" 5]
def art154b_lid5_afgestemd (overleg : List Politiewet2012.Art13_Deelnemer) (inzetEnWerkwijzeBesproken : Bool) : Bool :=
  Politiewet2012.art13_driehoeksoverleg overleg && inzetEnWerkwijzeBesproken

/-! ## Art. 154c–154e: rapport en bekendmaking -/

/-- Het rapport over de overtreding (art. 154c). -/
@[artikel "154c"]
structure Overlastrapport where
  /-- De eisen van art. 5:48 Awb. -/
  awb : Awb.Boeterapport
  /-- Lid 2: de opsteller is ondergeschikt aan het bestuursorgaan en buitengewoon opsporingsambtenaar; `none`: het bestuursorgaan maakte
  het zelf op. -/
  gemachtigde : Option (Bool × Bool)
  /-- Lid 3: het rapport noemt het bestuursorgaan dat de boete zal opleggen. -/
  noemtBestuursorgaan : Bool
  /-- Lid 1: terstond opgemaakt en in afschrift uitgereikt. -/
  terstondUitgereikt : Bool
  /-- Lid 1: "zo mogelijk". -/
  terstondMogelijk : Bool
  deriving DecidableEq, Repr

/-- Art. 154c lid 1–3: het rapport is in orde. -/
@[artikel "154c" 1, artikel "154c" 2, artikel "154c" 3]
def Overlastrapport.inOrde (r : Overlastrapport) : Bool :=
  r.awb.voldoet && r.gemachtigde.all (fun (ondergeschikt, boa) => ondergeschikt && boa) && r.noemtBestuursorgaan &&
    (!r.terstondMogelijk || r.terstondUitgereikt)

/-- Een handhaver die geen buitengewoon opsporingsambtenaar is, kan geen geldig rapport opmaken. -/
theorem Overlastrapport.alleenBoa (r : Overlastrapport) (b : Bool) (h : r.gemachtigde = some (b, false)) : r.inOrde = false := by
  simp [inOrde, h]

/-- Art. 154d: art. 5:53 Awb (rapport verplicht en zienswijze bij zwaardere boeten) geldt niet. -/
@[artikel "154d"]
def art154d_zwareProcedure (maximum : Nat) : Bool := Awb.art5_53_geldt maximum (andersBepaald := true)

/-- Dat maakt verschil: de maxima van art. 154b lid 6 liggen boven de grens van € 340 uit art. 5:53 Awb. -/
theorem art154d_maaktVerschil (rechtspersoon : Bool) :
    Awb.art5_53_geldt (art154b_lid6_maximum rechtspersoon) = true ∧
      art154d_zwareProcedure (art154b_lid6_maximum rechtspersoon) = false := by
  cases rechtspersoon <;> decide

/-- De pogingen om de boetebeschikking te bezorgen (art. 154e). `A` is het type van de adressen. -/
@[artikel "154e"]
structure Bezorging (A : Type) where
  opgegevenAdres : A
  /-- Het adres in de basisregistratie personen; `none` als hij niet is ingeschreven. -/
  brpAdres : Option A
  onbestelbaarOpgegeven : Bool
  onbestelbaarBrp : Bool

/-- Art. 154e: waarheen de beschikking achtereenvolgens gaat. -/
@[artikel "154e"]
def Bezorging.adressen {A : Type} [DecidableEq A] (b : Bezorging A) : List A :=
  b.opgegevenAdres :: if b.onbestelbaarOpgegeven then (b.brpAdres.filter (· != b.opgegevenAdres)).toList else []

/-- Art. 154e: geldt de beschikking als bekend? Bezorgd is bekend. Onbestelbaar op het BRP-adres is ook bekend: een onjuiste inschrijving
komt voor rekening van de overtreder. Interpretatiekeuze: dat geldt ook als het opgegeven adres het BRP-adres is. Staat hij nergens
ingeschreven, dan zwijgt de wet en is de beschikking niet bekend. -/
@[artikel "154e"]
def Bezorging.bekend {A : Type} [DecidableEq A] (b : Bezorging A) : Bool :=
  !b.onbestelbaarOpgegeven || b.brpAdres.any (fun a => a == b.opgegevenAdres || !b.onbestelbaarBrp || b.onbestelbaarBrp)

/-- Wie in de basisregistratie staat, kan zich er nooit op beroepen dat de boete hem niet heeft bereikt. -/
theorem Bezorging.ingeschrevenIsBekend {A : Type} [DecidableEq A] (b : Bezorging A) (a : A) (h : b.brpAdres = some a) :
    b.bekend = true := by
  simp only [bekend, h, Option.any_some]; cases b.onbestelbaarBrp <;> simp

vereist WetBasisregistratiePersonen art "2.7" voor Bezorging omdat "het adres in de basisregistratie personen"

/-! ## Art. 154k en 154n: beroep bij de kantonrechter -/

/-- De rechtsbescherming tegen een sanctie van het gemeentebestuur. -/
@[artikel "154k" 1]
structure Boeteberoep where
  /-- De kantonrechter, niet de bestuursrechter. -/
  bijKantonrechter : Bool
  /-- Hoofdstuk 8 Awb geldt. -/
  hoofdstuk8Awb : Bool
  deriving DecidableEq, Repr

/-- Art. 154k lid 1: tegen de boete staat beroep open bij de rechtbank, sector kanton; hoofdstuk 8 Awb geldt niet. -/
@[artikel "154k" 1]
def art154k_beroep : Boeteberoep := ⟨true, false⟩

/-- Art. 154k lid 2: geldt dit artikel van de Wahv hier ook? Van art. 13a alleen lid 1. -/
@[artikel "154k" 2]
def art154k_lid2_wahv (nummer : String) (lid : Nat) : Bool :=
  if nummer == "6" then lid == 2
  else if nummer == "13a" then lid == 1
  else nummer ∈ ["10", "12", "13", "13b", "14", "15", "16", "17", "19", "20", "20a", "20b", "20c", "20d"]

vereist WetAdministratiefrechtelijkeHandhavingVerkeersvoorschriften art "6" lid 2 voor art154k_lid2_wahv omdat "het beroepschrift"
vereist WetAdministratiefrechtelijkeHandhavingVerkeersvoorschriften art "13" voor art154k_lid2_wahv omdat "de beslissing van de rechter"
vereist WetAdministratiefrechtelijkeHandhavingVerkeersvoorschriften art "14" voor art154k_lid2_wahv omdat "hoger beroep"

/-- De zekerheid die de indiener van het beroep stelt (art. 154n). -/
@[artikel "154n"]
structure Zekerheid where
  boete : Nat
  /-- Lid 3: de dag waarop de griffie op de verplichting wees. -/
  mededelingGriffie : Dag
  gesteldOp : Option Dag := none
  gesteldBedrag : Nat := 0
  /-- Lid 3: de indiener kan redelijkerwijs niet in verzuim worden geacht. -/
  nietInVerzuim : Bool := false
  deriving DecidableEq, Repr

/-- Art. 154n lid 3: de laatste dag: twee weken na de mededeling, met de Algemene termijnenwet. -/
@[artikel "154n" 3]
def Zekerheid.uiterlijk (z : Zekerheid) : Option Dag := AlgemeneTermijnenwet.einddag z.mededelingGriffie (.weken 2)

/-- Art. 154n lid 1 en 3: er is op tijd zekerheid gesteld, ter hoogte van de hele boete. -/
@[artikel "154n" 1, artikel "154n" 3]
def Zekerheid.tijdig (z : Zekerheid) : Bool :=
  decide (z.boete ≤ z.gesteldBedrag) && z.gesteldOp.any fun d => z.uiterlijk.any (d ≤ ·)

/-- Art. 154n lid 3: is het beroep ontvankelijk wat de zekerheid betreft? -/
@[artikel "154n" 3]
def Zekerheid.ontvankelijk (z : Zekerheid) : Bool := z.tijdig || z.nietInVerzuim

/-- Art. 154n lid 1 en 2: de laatste dag voor de behandeling: zes weken na de zekerheid of het einde van de termijn daarvoor, zo nodig
vier weken later als het bestuursorgaan is tegemoetgekomen. -/
@[artikel "154n" 1, artikel "154n" 2]
def Zekerheid.behandelingUiterlijk (z : Zekerheid) (tegemoetgekomen verlengd : Bool) : Option Dag := do
  let begin_ ← z.gesteldOp <|> z.uiterlijk
  let eerste ← AlgemeneTermijnenwet.einddag begin_ (.weken 6)
  if tegemoetgekomen && verlengd then AlgemeneTermijnenwet.einddag eerste (.weken 4) else some eerste

/-- Een boete van € 150, mededeling op vrijdag 9 februari 2024: zekerheid tot en met 23 februari, behandeling voor 6 april. -/
example : let z : Zekerheid := { boete := 150, mededelingGriffie := Datum.nr ⟨2024, 2, 9⟩ }
    z.uiterlijk = some (Datum.nr ⟨2024, 2, 23⟩) ∧ z.behandelingUiterlijk false false = some (Datum.nr ⟨2024, 4, 5⟩) ∧
    z.ontvankelijk = false := by decide +kernel

/-- Art. 154n lid 4 en 5: na de onherroepelijke beslissing vervalt de zekerheid. Wat van de boete overblijft, gaat ervan af; de rest
krijgt de indiener terug. -/
@[artikel "154n" 4, artikel "154n" 5]
def Zekerheid.terug (z : Zekerheid) (boeteNaBeslissing : Nat) : Nat := z.gesteldBedrag - boeteNaBeslissing

/-! ## Art. 154l en 154m: betaling en invordering -/

/-- Art. 154l: betalen binnen zes weken nadat de boete onherroepelijk is. -/
@[artikel "154l"]
def art154l_uiterlijk (onherroepelijk : Dag) : Option Dag := AlgemeneTermijnenwet.einddag onherroepelijk (.weken 6)

/-- Art. 154m lid 1 en 2: kan nog worden ingevorderd? De boete wordt ingevorderd als een gemeentelijke belasting, maar verjaart na twee
jaar en wordt niet kwijtgescholden wegens betalingsonmacht. -/
@[artikel "154m" 1, artikel "154m" 2]
def art154m_invorderbaar (onherroepelijk dag : Dag) (_onvermogenTotBetalen : Bool) : Bool :=
  decide (onherroepelijk ≤ dag) && decide (dag < Kalender.jarenLater onherroepelijk 2)

end Wetgeving.Gemeentewet
