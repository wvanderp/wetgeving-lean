import Wetgeving.Rijk.WetOpDeOndernemingsraden.H03.Faciliteiten

/-!
# Wet op de ondernemingsraden, hoofdstuk VII en VIIA (art. 37–42, 46 en 46a): bedrijfscommissies en de Raad

Bron: BWBR0002747, toestand van 18 februari 2023.
<https://wetten.overheid.nl/BWBR0002747/2023-02-18>

"De Raad" is de Sociaal-Economische Raad (art. 1 lid 1 onder b). Een bedrijfscommissie bemiddelt en krijgt de meldingen van art. 5a en 32; de helft van de leden komt
van werkgevers, de andere helft van vakbonden.
-/

namespace Wetgeving.WetOpDeOndernemingsraden

/-- De samenstelling van een bedrijfscommissie (art. 37 lid 2 en 38 lid 1). -/
@[artikel "37" 1, artikel "37" 2, artikel "38" 1]
structure Bedrijfscommissie where
  /-- Het aantal leden dat elke aangewezen organisatie van ondernemers benoemt. -/
  doorOndernemers : List Nat
  /-- Het aantal leden dat elke aangewezen organisatie van werknemers benoemt. -/
  doorWerknemers : List Nat
  plaatsvervangers : Nat
  deriving DecidableEq, Repr

@[artikel "37" 2]
def Bedrijfscommissie.leden (b : Bedrijfscommissie) : Nat := b.doorOndernemers.sum + b.doorWerknemers.sum

/-- Art. 37 lid 2 en 38 lid 1: minstens zes leden, even veel plaatsvervangers, en van elke kant de helft. -/
@[artikel "37" 2, artikel "38" 1, artikel "38" 2]
def Bedrijfscommissie.geldig (b : Bedrijfscommissie) : Bool :=
  decide (6 ≤ b.leden) && b.plaatsvervangers == b.leden && b.doorOndernemers.sum == b.doorWerknemers.sum

/-- **Het even aantal van art. 37 volgt al uit de gelijke helften van art. 38**, en elke kant heeft er minstens drie. -/
theorem bedrijfscommissie_even (b : Bedrijfscommissie) (h : b.geldig = true) : b.leden % 2 = 0 ∧ 3 ≤ b.doorWerknemers.sum := by
  simp only [Bedrijfscommissie.geldig, Bool.and_eq_true, beq_iff_eq] at h
  have h1 := of_decide_eq_true h.1.1
  have h2 := h.2
  unfold Bedrijfscommissie.leden at h1 ⊢
  omega

/-- Een organisatie die leden benoemt (art. 41). -/
@[artikel "41" 1, artikel "41" 2]
structure Benoemer where
  leden : Nat
  /-- Zij betaalde haar bijdrage niet binnen de gestelde termijn. -/
  inGebreke : Bool := false
  /-- De Raad trok daarom haar aanwijzing in; de dag waarop dat besluit bij de commissie binnenkwam. -/
  ingetrokken : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 41 lid 1: haar deel van de kosten, naar evenredigheid van het aantal leden dat zij benoemt. Het deel dat anders is gedekt, telt niet mee. In eurocent, naar
beneden afgerond. -/
@[artikel "41" 1]
def Benoemer.bijdrage (b : Benoemer) (kosten andersGedekt : Nat) (alleLeden : Nat) : Nat := (kosten - andersGedekt) * b.leden / alleLeden

/-- Art. 41 lid 2: hoeveel van haar leden er op dag `d` nog in de commissie zitten. -/
@[artikel "41" 2]
def Benoemer.zittendeLeden (b : Benoemer) (d : Dag) : Nat := if b.inGebreke && b.ingetrokken.any (· ≤ d) then 0 else b.leden

/-- **Wie niet betaalt, verliest zijn stoelen maar niet zijn schuld.** De intrekking werkt pas als het besluit bij de commissie binnen is. -/
theorem benoemer_inGebreke (n k a t : Nat) (i d : Nat) : (Benoemer.mk n true (some i)).zittendeLeden d = (if i ≤ d then 0 else n) ∧
    (Benoemer.mk n true (some i)).bijdrage k a t = (Benoemer.mk n false none).bijdrage k a t := by
  refine ⟨?_, rfl⟩
  by_cases h : i ≤ d <;> simp [Benoemer.zittendeLeden, h]

/-- De helft van de leden betaalt de helft: werkgevers en vakbonden dragen samen elk evenveel. -/
theorem bijdrage_gelijk (b : Bedrijfscommissie) (h : b.geldig = true) (k a : Nat) :
    (Benoemer.mk b.doorOndernemers.sum false none).bijdrage k a b.leden = (Benoemer.mk b.doorWerknemers.sum false none).bijdrage k a b.leden := by
  simp only [Bedrijfscommissie.geldig, Bool.and_eq_true, beq_iff_eq] at h
  simp only [Benoemer.bijdrage, h.2]

/-- Art. 42: wie bij een bedrijfscommissie werkt, heeft de geheimhoudingsplicht van art. 20 lid 1 en 6. De uitzonderingen van lid 3 en 4 zijn niet overgenomen. -/
@[artikel "42"]
def art42_magVertellen (v : Vernomen) : Bool := !v.geheim

/-- **De bedrijfscommissie zwijgt strenger dan de raad**: tegen de onderzoeker van de rechter mag een raadslid praten, een commissielid naar de letter niet. -/
theorem art42_strenger (v : Vernomen) (h : v.geheim = true) (n : Bool) :
    art42_magVertellen v = false ∧ art20_magVertellen v .onderzoekerVanRechter n = true := by simp [art42_magVertellen, art20_magVertellen, h]

/-- Een taak of bevoegdheid van de Raad (art. 5, 8, 37–39, 41, 46 en 46a). -/
@[artikel "5" 1, artikel "8" 2, artikel "37" 1, artikel "38" 1, artikel "39" 1, artikel "39" 2, artikel "41" 2, artikel "46" 1, artikel "46" 2, artikel "46a"]
inductive RaadBevoegdheid where
  /-- Art. 5. -/
  | ontheffing
  /-- Art. 8 lid 2 en 3. -/
  | reglementsverordening
  /-- Art. 37: bedrijfscommissies instellen. -/
  | bedrijfscommissieInstellen
  /-- Art. 38: organisaties aanwijzen en het aantal leden verdelen. -/
  | organisatiesAanwijzen
  /-- Art. 39: samenstelling, werkwijze en voorzitterschap regelen. -/
  | werkwijzeRegelen
  /-- Art. 41 lid 2. -/
  | aanwijzingIntrekken
  /-- Art. 46: kiezen welke commissie bevoegd is, of een aparte instellen. -/
  | commissieKiezen
  /-- Art. 46a: de medezeggenschap bevorderen. -/
  | bevorderen
  deriving DecidableEq, Repr

vereist WetOpDeSociaalEconomischeRaad voor RaadBevoegdheid omdat "art. 1 lid 1 onder b: wat de Raad is"

/-- Art. 8 lid 2 en 39: waarvoor de Raad een verordening gebruikt. Art. 39 lid 2 spreekt van "regelen". -/
@[artikel "8" 2, artikel "39" 1]
def RaadBevoegdheid.bijVerordening : RaadBevoegdheid → Bool
  | .reglementsverordening | .werkwijzeRegelen => true
  | _ => false

/-- Welke commissie optreedt (art. 46). De Raad kiest alleen als er "meer dan één" bevoegd zou zijn; is er geen enkele, dan geeft art. 46 hem die macht niet. -/
@[artikel "46" 1, artikel "46" 2]
def art46_bevoegd {Commissie : Type} (bevoegd : List Commissie) (aangewezen : Option Commissie) : Option Commissie :=
  match bevoegd with
  | [] => none
  | [c] => some c
  | _ => aangewezen

/-- Zijn er twee kandidaten, dan is er zonder besluit van de Raad geen bevoegde commissie. -/
theorem art46_besluitNodig {C : Type} (a b : C) (c : Option C) : art46_bevoegd [a, b] c = c := rfl

/-- **De Raad kiest alleen bij samenloop.** Is er één commissie bevoegd, dan blijft zij dat, en waar er geen is, kan de Raad er niet via art. 46 een aanwijzen. -/
theorem art46_alleenBijSamenloop {C : Type} (l : List C) (h : l.length ≤ 1) (a b : Option C) : art46_bevoegd l a = art46_bevoegd l b ∧ art46_bevoegd l a = l.head? := by
  match l, h with
  | [], _ => exact ⟨rfl, rfl⟩
  | [_], _ => exact ⟨rfl, rfl⟩

/-- Het jaarverslag van een bedrijfscommissie (art. 40 en, bij de overheid, 46d onder g). -/
@[artikel "40" 1, artikel "46d"]
inductive Verslagontvanger where
  | ministerSocialeZaken
  | raad
  /-- Alleen voor een commissie die de minister van Binnenlandse Zaken instelde. -/
  | ministerBinnenlandseZaken
  deriving DecidableEq, Repr

/-- Art. 40 lid 1 en 46d onder g: wie het verslag krijgt. -/
@[artikel "40" 1, artikel "46d"]
def Verslagontvanger.krijgt (ingesteldDoorBZK : Bool) : Verslagontvanger → Bool
  | .ministerSocialeZaken | .raad => true
  | .ministerBinnenlandseZaken => ingesteldDoorBZK

/-- "Onverminderd artikel 40": bij de overheid komt er een ontvanger bij, en valt er geen af. -/
theorem verslag_overheid (o : Verslagontvanger) (h : o.krijgt false = true) : o.krijgt true = true := by cases o <;> simp_all [Verslagontvanger.krijgt]

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Zes leden, evenveel plaatsvervangers en gelijke helften; vier leden, een plaatsvervanger te weinig of vier tegen twee kan niet. -/
theorem bedrijfscommissie_elkeEis : (Bedrijfscommissie.mk [2, 1] [3] 6).geldig = true ∧ (Bedrijfscommissie.mk [2] [2] 4).geldig = false ∧ (Bedrijfscommissie.mk [3] [3] 5).geldig = false ∧
    (Bedrijfscommissie.mk [4] [2] 6).geldig = false := by decide

/-- Een organisatie die twee van de zes leden benoemt, draagt een derde van wat niet op een andere manier is gedekt. -/
theorem bijdrage_evenredig : (Benoemer.mk 2 false none).bijdrage 90000 30000 6 = 20000 := by decide

/-- Zonder wanbetaling verliest een organisatie haar leden niet. -/
theorem benoemer_betaalt (n : Nat) (i : Option Dag) (d : Dag) : (Benoemer.mk n false i).zittendeLeden d = n := rfl

end Wetgeving.WetOpDeOndernemingsraden
