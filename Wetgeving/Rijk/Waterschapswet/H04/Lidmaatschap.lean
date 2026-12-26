import Wetgeving.Rijk.Bekendmakingswet.H01.Bekendmaking
import Wetgeving.Rijk.Waterschapswet.H04.Vereisten

/-!
# Waterschapswet, hoofdstuk IV § 2: benoeming, toelating en vervanging bij de geborgde zetels (art. 15–24)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

Voor de gekozen leden regelt de Kieswet dit alles. De Waterschapswet herhaalt die regels voor de vier geborgde zetels, met de benoemende organisatie op de plaats van het centraal stembureau. Art. 25, 27 en 30 zijn vervallen.
-/

namespace Wetgeving.Waterschapswet

/-- Art. 15: voor wie § 2 geldt: de vertegenwoordigers die door een organisatie zijn benoemd. -/
@[artikel "15" 1, artikel "15" 2]
def Categorie.paragraaf2Geldt : Categorie → Bool
  | .ongebouwd | .natuur => true
  | .ingezetenen => false

/-- Art. 16 lid 1 en 2: de dag van aftreden in het verkiezingsjaar: de woensdag van 29 maart tot en met 4 april. Benoemd wordt voor vier jaren. -/
@[artikel "16" 1, artikel "16" 2]
def art16_aftreden (benoemdInJaar : Nat) : Dag := Kieswet.weekdagIn .woensdag (Datum.nr ⟨benoemdInJaar + 4, 3, 29⟩)

/-- Art. 16 lid 3: wie een opengevallen plaats vult, maakt de periode van zijn voorganger af. -/
@[artikel "16" 3]
def art16_lid3_aftreden (aftredenVoorganger : Dag) : Dag := aftredenVoorganger

/-- **Gekozen en benoemde leden treden op dezelfde dag af**: art. 16 is gelijk aan art. C 4 Kieswet. Het bestuur van 2023 zit tot woensdag 31 maart 2027. -/
theorem art16_gelijkMetKieswet (jaar : Nat) (d : Dag) (c : Categorie) : art16_aftreden jaar = Kieswet.art_C1_lid2_aftreden (jaar + 4) ∧ art16_lid3_aftreden d = Kieswet.art_C5_aftreden d ∧ art16_aftreden 2023 = Datum.nr ⟨2027, 3, 31⟩ ∧
    c.paragraaf2Geldt = (c.toegang == .benoemingDoorOrganisatie) := by
  refine ⟨rfl, rfl, by decide +kernel, by cases c <;> rfl⟩

/-! ## Art. 17 en 18: kennisgeving en aanvaarding -/

/-- Art. 17: de organisatie bericht de benoemde en het algemeen bestuur tegelijk en schriftelijk. -/
@[artikel "17"]
def art17_inOrde (aanBenoemde aanAlgemeenBestuur tegelijkEnSchriftelijk : Bool) : Bool := aanBenoemde && aanAlgemeenBestuur && tegelijkEnSchriftelijk

/-- Art. 18 lid 1 en 23 lid 1: de laatste dag om de benoeming te aanvaarden: de tiende dag, bij een benoeming na de eerste samenkomst de achtentwintigste, en voor een tijdelijke vervanger weer de tiende. -/
@[artikel "18" 1, artikel "23" 1]
def art18_uiterlijk (b : Kieswet.Benoeming) (dagtekening : Dag) : Option Dag := AlgemeneTermijnenwet.einddag dagtekening (.dagen (match b with | .tussentijds => 28 | .voorEersteSamenkomst | .tijdelijkeVervanger => 10))

/-- Hoe een benoemde reageert (art. 18). -/
@[artikel "18" 1, artikel "18" 5, artikel "18" 6, artikel "18" 7]
structure Reactie where
  /-- Lid 1 en 5: de dag waarop de schriftelijke mededeling er is, en of zij aanvaardt. -/
  mededeling : Option (Dag × Bool)
  /-- Lid 7: hij komt vóór de toelating op zijn aanvaarding terug. -/
  teruggekomen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 18 lid 1, 5, 6 en 7: is de benoeming aanvaard? Zwijgen geldt als weigeren. -/
@[artikel "18" 1, artikel "18" 5, artikel "18" 6, artikel "18" 7]
def Reactie.aanvaard (r : Reactie) (b : Kieswet.Benoeming) (dagtekening : Dag) : Bool :=
  !r.teruggekomen && r.mededeling.any fun (dag, ja) => ja && (art18_uiterlijk b dagtekening).any (dag ≤ ·)

/-- **De termijnen zijn die van art. V 2 Kieswet**: brief van 2 maart 2026, laatste dag 12 maart, tussentijds 30 maart. Wie niets laat horen of te laat is, heeft geen zetel. -/
theorem art18_alsKieswet (t : Bool) : let d := Datum.nr ⟨2026, 3, 2⟩
    [Kieswet.Benoeming.voorEersteSamenkomst, .tussentijds, .tijdelijkeVervanger].map (art18_uiterlijk · d) = [Kieswet.Benoeming.voorEersteSamenkomst, .tussentijds, .tijdelijkeVervanger].map (fun b => some (Kieswet.art_V2_lid1_uiterlijk b d)) ∧
    art18_uiterlijk .tussentijds d = some (Datum.nr ⟨2026, 3, 30⟩) ∧ (Reactie.mk (some (d + 10, true)) t).aanvaard .voorEersteSamenkomst d = !t ∧ (Reactie.mk (some (d + 11, true)) false).aanvaard .voorEersteSamenkomst d = false ∧
    (Reactie.mk (some (d + 1, false)) false).aanvaard .tussentijds d = false ∧ (Reactie.mk none t).aanvaard .tussentijds d = false := by cases t <;> decide +kernel

/-- Een stuk dat de benoemde bij zijn aanvaarding overlegt (art. 18 lid 2–4). -/
@[artikel "18" 2, artikel "18" 3, artikel "18" 4]
def art18_stukken (wasAlLid unieburger : Bool) : List Kieswet.Stuk :=
  [.openbareBetrekkingen] ++ (if wasAlLid then [] else [.afschriftBrp]) ++ if unieburger then [] else [.verblijfsgegevens]

/-- **Van een benoemde zonder EU-nationaliteit vraagt de Waterschapswet verblijfsgegevens; van een gekozene in hetzelfde bestuur vraagt de Kieswet die niet** (art. V 3 lid 4 noemt alleen de raad). Bij hem moet uit het afschrift
wel blijken dat hij kiesgerechtigd is (lid 2). Verder zijn de stukken gelijk. -/
theorem art18_stukken_verschil (l : Bool) : art18_stukken l true = Kieswet.art_V3_stukken .algemeenBestuur l false true ∧ (art18_stukken l false).contains .verblijfsgegevens = true ∧
    (Kieswet.art_V3_stukken .algemeenBestuur l false false).contains .verblijfsgegevens = false := by cases l <;> decide

/-! ## Art. 18 lid 8, 19, 20 en 24: toelating en begin -/

/-- Wat de voorzitter aan de organisatie moet melden. -/
@[artikel "18" 5, artikel "18" 8, artikel "19" 2, artikel "20" 1, artikel "20" 2, artikel "20" 4, artikel "22" 4]
inductive Gebeurtenis where
  | aanvaard | nietAanvaard
  /-- Art. 19 lid 2: hier hoort ook de benoemde het zelf. -/
  | nietToegelaten
  /-- Art. 20 lid 1: onherroepelijk vastgesteld dat hij geen lid meer is. -/
  | nietMeerLid
  | overleden | ontslagGenomen | tijdelijkOntslag
  | toegelaten
  deriving DecidableEq, Repr

@[inherit_doc Gebeurtenis, artikel "18" 5, artikel "18" 8, artikel "19" 2, artikel "20" 1, artikel "20" 2, artikel "20" 4, artikel "22" 4]
def Gebeurtenis.meldenAanOrganisatie : Gebeurtenis → Bool
  | .toegelaten => false
  | .aanvaard | .nietAanvaard | .nietToegelaten | .nietMeerLid | .overleden | .ontslagGenomen | .tijdelijkOntslag => true

/-- Art. 19 lid 3, 20 lid 5 en 23 lid 1: moet de organisatie een nieuwe vertegenwoordiger benoemen? -/
@[artikel "19" 3, artikel "20" 5, artikel "23" 1]
def Gebeurtenis.opnieuwBenoemen : Gebeurtenis → Bool
  | .nietToegelaten | .nietMeerLid | .overleden | .ontslagGenomen | .tijdelijkOntslag => true
  | .aanvaard | .nietAanvaard | .toegelaten => false

/-- **Slaat de benoemde de zetel af, dan zegt de wet niet dat de organisatie een ander moet benoemen.** Bij niet-toelating, overlijden en ontslag staat dat er wel. -/
theorem weigering_zonderVervolg (g : Gebeurtenis) : (g.meldenAanOrganisatie = true ∧ g.opnieuwBenoemen = false ↔ g = .aanvaard ∨ g = .nietAanvaard) ∧ (g.meldenAanOrganisatie = false ↔ g = .toegelaten) := by cases g <;> decide

/-- Art. 19 lid 1: laat het algemeen bestuur de benoemde toe? Het toetst alleen de vereisten van art. 31, de verboden handelingen van art. 33 en of de benoeming volgens wet en reglement ging. -/
@[artikel "19" 1]
def art19_toelaten {G : Type} (c : Categorie) (p : Kieswet.Persoon G) (gebied : G → Bool) (dag : Datum) (betrekkingen : List Betrekking) (verbodenHandeling : Bool) (g : GeborgdeBenoeming) : Bool :=
  !art31_lid3_eindigt c p gebied dag betrekkingen && !verbodenHandeling && g.inOrde

/-- **Het algemeen bestuur kiest zijn geborgde leden niet: wie aan de regels voldoet, moet worden toegelaten.** Elke grond telt. -/
theorem art19_elkeEis (v d t b : Bool) : let p : Kieswet.Persoon Nat := { geboren := ⟨1980, 1, 1⟩, nederlander := true, unieburger := true, woonplaats := .gemeente 1 }
    art19_toelaten .ongebouwd p (· == 1) ⟨2026, 12, 1⟩ [.raadslid] v ⟨1, false, d, t, b⟩ = (!v && d && t && b) ∧ art19_toelaten .ongebouwd p (· == 1) ⟨2026, 12, 1⟩ [.gedeputeerde true] false ⟨1, false, true, true, true⟩ = false ∧
    art19_toelaten .ongebouwd p (· == 2) ⟨2026, 12, 1⟩ [] false ⟨1, false, true, true, true⟩ = false := by cases v <;> cases d <;> cases t <;> cases b <;> decide +kernel

/-- Art. 19 lid 3: de laatste dag voor een nieuwe benoeming na niet-toelating: de dertigste dag na ontvangst van het bericht. -/
@[artikel "19" 3]
def art19_lid3_uiterlijk (ontvangst : Dag) : Option Dag := AlgemeneTermijnenwet.einddag ontvangst (.dagen 30)

/-- Een ontslag dat een lid neemt (art. 20 lid 3 en 4). -/
@[artikel "20" 3, artikel "20" 4]
structure Ontslagneming where
  /-- Lid 4: schriftelijk aan de voorzitter bericht; de dag daarvan. -/
  bericht : Dag
  /-- De gevraagde ingangsdag. -/
  ingang : Dag
  schriftelijkAanVoorzitter : Bool
  deriving DecidableEq, Repr

/-- Art. 20 lid 3 en 4: is het ontslag geldig? Te allen tijde, maar niet met terugwerkende kracht. Intrekken kan niet meer. -/
@[artikel "20" 3, artikel "20" 4]
def Ontslagneming.geldig (o : Ontslagneming) (_wilIntrekken : Bool) : Bool := o.schriftelijkAanVoorzitter && decide (o.bericht ≤ o.ingang)

/-- Art. 20 lid 6 en 23 lid 4: blijft het lid dat ontslag nam nog lid? Tot de toelating van zijn opvolger onherroepelijk is; een tijdelijke vervanger niet. -/
@[artikel "20" 6, artikel "23" 4]
def art20_lid6_blijftNogLid (vervanger opvolgerOnherroepelijkToegelaten : Bool) : Bool := !vervanger && !opvolgerOnherroepelijkToegelaten

/-- **Bij een geborgde zetel kan een lid niet weg voordat er een opvolger is, hoe lang de organisatie ook wacht.** Een gekozen lid komt volgens art. X 6 Kieswet ook vrij als vaststaat dat er geen opvolger komt. -/
theorem art20_lid6_naastKieswet (v o w s : Bool) : art20_lid6_blijftNogLid v o = Kieswet.art_X6_blijftNogLid .algemeenBestuur v o false ∧ art20_lid6_blijftNogLid false false = true ∧ Kieswet.art_X6_blijftNogLid .algemeenBestuur false false true = false ∧
    (Ontslagneming.mk 10 10 s).geldig w = s ∧ (Ontslagneming.mk 10 9 true).geldig w = false ∧ art19_lid3_uiterlijk (Datum.nr ⟨2026, 9, 1⟩) = some (Datum.nr ⟨2026, 10, 1⟩) := by
  cases v <;> cases o <;> cases w <;> cases s <;> decide +kernel

/-- Art. 24 lid 1: de benoeming komt in het waterschapsblad. -/
@[artikel "24" 1]
def art24_blad : Option Bekendmakingswet.Blad := Bekendmakingswet.art2_blad .waterschap

/-- Art. 24 lid 2: is de benoemde op deze dag lid? Vanaf de dag waarop het besluit over zijn toelating aan hem bekend is gemaakt. -/
@[artikel "24" 2]
def art24_lid2_isLid (toelatingBekendAanBenoemde : Option Dag) (dag : Dag) : Bool := toelatingBekendAanBenoemde.any (· ≤ dag)

/-- De mededeling in het waterschapsblad maakt hem nog geen lid; het bericht aan hemzelf wel. Ook berichten over verkiezingen van het algemeen bestuur staan in dat blad. -/
theorem art24_begin (d : Dag) (a b c : Bool) : art24_blad = some .waterschapsblad ∧ Kieswet.Vertegenwoordiging.algemeenBestuur.blad = .waterschapsblad ∧ art24_lid2_isLid none d = false ∧ art24_lid2_isLid (some d) d = true ∧ art24_lid2_isLid (some (d + 1)) d = false ∧
    art17_inOrde a b c = (a && b && c) := by
  refine ⟨rfl, rfl, ?_⟩
  simp [art24_lid2_isLid, art17_inOrde]

/-! ## Art. 21–23: tijdelijk ontslag bij zwangerschap en ziekte -/

/-- Waarom een lid tijdelijk ontslag vraagt (art. 21 lid 1 en 2). -/
@[artikel "21" 1, artikel "21" 2]
inductive Verlofgrond where
  | zwangerschap (ingang bevalling : Dag)
  /-- Hij kan het lidmaatschap niet uitoefenen, en een hervatting binnen acht weken is niet aannemelijk. -/
  | ziekte (nietInStaat nietBinnenAchtWeken : Bool)
  deriving DecidableEq, Repr

/-- Art. 21 lid 1, 2 en 4 en 22 lid 2: moet de voorzitter het tijdelijk ontslag verlenen? In overeenstemming met de verklaring van arts of verloskundige, en ten hoogste drie keer per zittingsperiode. -/
@[artikel "21" 1, artikel "21" 2, artikel "21" 4, artikel "22" 2]
def Verlofgrond.verlenen (v : Verlofgrond) (verklaring : Bool) (alVerleend : Nat) : Bool :=
  verklaring && decide (alVerleend < 3) && match v with
    | .zwangerschap ingang bevalling => decide (bevalling ≤ ingang + weken 6) && decide (ingang + weken 4 ≤ bevalling)
    | .ziekte nietInStaat lang => nietInStaat && lang

/-- Art. 21 lid 2: bij ziekte begint het de dag na de bekendmaking van de beslissing, bij zwangerschap op de gevraagde dag. -/
@[artikel "21" 1, artikel "21" 2, artikel "22" 3]
def Verlofgrond.ingang (v : Verlofgrond) (bekendmaking : Dag) : Dag :=
  match v with
  | .zwangerschap ingang _ => ingang
  | .ziekte _ _ => bekendmaking + 1

/-- Art. 21 lid 3 en 23 lid 2: het lid is terug en de vervanger weg op de dag waarop zestien weken zijn verstreken. -/
@[artikel "21" 3, artikel "23" 2]
def art21_lid3_terug (ingang : Dag) : Dag := ingang + weken 16

/-- Art. 22 lid 1: de voorzitter beslist uiterlijk op de veertiende dag na indiening. -/
@[artikel "22" 1]
def art22_uiterlijk (indiening : Dag) : Option Dag := AlgemeneTermijnenwet.einddag indiening (.dagen 14)

/-- Art. 23 lid 1–3: is er een (nieuwe) tijdelijke vervanger nodig? Zolang het tijdelijk ontslag loopt en er geen vervanger zit. -/
@[artikel "23" 1, artikel "23" 2, artikel "23" 3]
def art23_vervangerNodig (ingang dag : Dag) (vervangerZit : Bool) : Bool := decide (ingang ≤ dag) && decide (dag < art21_lid3_terug ingang) && !vervangerZit

/-- **Het verlof van een benoemd lid is dat van een gekozen lid**: dezelfde grenzen als art. X 10 en X 11 Kieswet. -/
theorem art21_alsKieswet (i b : Nat) (n : Nat) (s l : Bool) : (Verlofgrond.zwangerschap i b).verlenen true n = (Kieswet.art_X10_lid4_magNog n && Kieswet.art_X10_lid1_ingang i b) ∧ art21_lid3_terug i = Kieswet.art_X10_lid3_terug i ∧
    (Verlofgrond.ziekte true true).verlenen true 0 = (Kieswet.art_X10_lid2_ingang true i).isSome ∧ (Kieswet.art_X10_lid2_ingang true i) = some ((Verlofgrond.ziekte true true).ingang i) ∧ (Verlofgrond.ziekte s l).verlenen true 2 = (s && l) ∧
    (Verlofgrond.ziekte s l).verlenen true 3 = false ∧ (Verlofgrond.zwangerschap i b).verlenen false n = false ∧ (Verlofgrond.zwangerschap i b).ingang n = i := by
  refine ⟨?_, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · simp only [Verlofgrond.verlenen, Kieswet.art_X10_lid4_magNog, Kieswet.art_X10_lid1_ingang, Bool.true_and]
  · cases s <;> cases l <;> rfl
  · rfl

/-- Vervanging loopt tot en met de dag voor de terugkeer, en alleen als er niemand zit. -/
theorem art23_grenzen (i : Dag) (z : Bool) : art23_vervangerNodig i i z = !z ∧ art23_vervangerNodig i (i + 111) z = !z ∧ art23_vervangerNodig i (i + 112) z = false ∧ art22_uiterlijk (Datum.nr ⟨2026, 11, 2⟩) = some (Datum.nr ⟨2026, 11, 16⟩) := by
  refine ⟨?_, ?_, ?_, by decide +kernel⟩ <;> cases z <;> simp [art23_vervangerNodig, art21_lid3_terug, weken]

end Wetgeving.Waterschapswet
