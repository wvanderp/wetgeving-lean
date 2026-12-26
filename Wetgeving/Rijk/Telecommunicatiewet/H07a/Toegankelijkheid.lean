import Basis.Looptijd
import Basis.Verwijzing

/-!
# Telecommunicatiewet, hoofdstuk 7a (art. 7a.1–7a.5): toegankelijke communicatiediensten

Bron: BWBR0009950, toestand 15 augustus 2026. In werking sinds 28 juni 2025 (Stb. 2024, 87 en 341), met overgangsrecht in art. VIII van
Stb. 2024, 87. <https://wetten.overheid.nl/BWBR0009950/2026-08-15>

Telefoon- en internetdiensten voor consumenten moeten bruikbaar zijn voor mensen met een beperking, volgens Richtlijn (EU) 2019/882. Die
richtlijn staat niet in Lean; of een dienst aan haar voorschriften voldoet, is invoer.
-/

namespace Wetgeving.Telecommunicatiewet

/-- De dag waarop hoofdstuk 7a in werking trad. -/
def ingangToegankelijkheid : Datum := ⟨2025, 6, 28⟩

/-- De dienstverlener, voor zover art. 7a.2 lid 3 en 4 naar hem kijken. Bedragen in euro. -/
@[artikel "7a.1", artikel "7a.2" 3]
structure Dienstverlener where
  werknemers : Nat
  jaaromzet : Nat
  balanstotaal : Nat
  /-- Lid 4 onder b: geld van anderen om de toegankelijkheid te verbeteren, publiek of particulier. -/
  externeFinanciering : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7a.2 lid 3: een kleine onderneming: minder dan tien werknemers en een jaaromzet of jaarlijks balanstotaal van ten hoogste
€ 2.000.000. Een van de twee bedragen is genoeg. -/
@[artikel "7a.2" 3]
def Dienstverlener.klein (d : Dienstverlener) : Bool :=
  decide (d.werknemers < 10) && (decide (d.jaaromzet ≤ 2000000) || decide (d.balanstotaal ≤ 2000000))

/-- Een aangeboden dienst. -/
@[artikel "7a.1", artikel "7a.2" 1, artikel "7a.2" 2]
structure Communicatiedienst where
  dienstverlener : Dienstverlener
  /-- Art. 7a.1: een elektronische communicatiedienst die op de markt van de Unie aan consumenten wordt aangeboden. -/
  voorConsumenten : Bool := true
  /-- Art. 7a.1: een transmissiedienst voor communicatie tussen machines; die valt erbuiten. -/
  machineToMachine : Bool := false
  /-- Art. 7a.2 lid 1: voldoet aan bijlage I, afdelingen III en IV onder a, van de richtlijn. -/
  toegankelijk : Bool
  /-- Art. 7a.2 lid 2, 7a.4 en 7a.5: voldoet aan art. 13 van de richtlijn en de regels bij algemene maatregel van bestuur. -/
  overigeEisen : Bool
  /-- Lid 4 onder a: naleving zou de wezenlijke aard van de dienst veranderen (open norm). -/
  fundamenteleWijziging : Bool := false
  /-- Lid 4 onder b: naleving is een onevenredige last (open norm). -/
  onevenredigeLast : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7a.2 lid 4: naleving wordt niet gevergd. Wie geld van anderen krijgt om toegankelijker te worden, kan zich niet op een onevenredige
last beroepen. -/
@[artikel "7a.2" 4]
def Communicatiedienst.uitgezonderd (c : Communicatiedienst) : Bool :=
  c.fundamenteleWijziging || (c.onevenredigeLast && !c.dienstverlener.externeFinanciering)

/-- Art. 7a.2 lid 1–4: de dienst is verboden. "Voor zover" in lid 4 is hier alles of niets: de uitzondering geldt voor het onderdeel waar
het om gaat. -/
@[artikel "7a.2" 1, artikel "7a.2" 2, artikel "7a.2" 3, artikel "7a.2" 4]
def Communicatiedienst.verboden (c : Communicatiedienst) : Bool :=
  c.voorConsumenten && !c.machineToMachine && !(c.toegankelijk && c.overigeEisen) && !c.dienstverlener.klein && !c.uitgezonderd

/-- **Klein zijn hangt niet alleen van het geld af.** Met tien werknemers geldt het verbod, hoe laag omzet en balanstotaal ook zijn. Met
negen werknemers is een laag balanstotaal genoeg, ook bij een hoge omzet. -/
theorem klein_grenzen :
    (∀ omzet balans f, (Dienstverlener.mk 10 omzet balans f).klein = false) ∧
    (∀ omzet f, (Dienstverlener.mk 9 omzet 2000000 f).klein = true) ∧
    (∀ f, (Dienstverlener.mk 9 2000001 2000001 f).klein = false) := by
  refine ⟨fun _ _ _ => ?_, fun _ _ => ?_, fun _ => ?_⟩ <;> simp [Dienstverlener.klein]

/-- **Subsidie neemt het beroep op een onevenredige last weg.** -/
theorem subsidie_geenOnevenredigeLast (c : Communicatiedienst) (hf : c.dienstverlener.externeFinanciering = true)
    (ha : c.fundamenteleWijziging = false) : c.uitgezonderd = false := by
  simp [Communicatiedienst.uitgezonderd, hf, ha]

/-- Een overeenkomst met een klant (art. VIII lid 2 van Stb. 2024, 87). -/
structure Dienstverleningscontract where
  gesloten : Datum
  /-- Na 28 juni 2025 gewijzigd. -/
  gewijzigd : Bool := false
  deriving DecidableEq, Repr

/-- Art. VIII lid 2 van Stb. 2024, 87: een contract van vóór 28 juni 2025 kan ongewijzigd doorlopen "uiterlijk tot vijf jaar na die datum".
Leeskeuze: de dag 28 juni 2030 zelf telt niet meer mee. -/
def Dienstverleningscontract.loopt (c : Dienstverleningscontract) (op : Datum) : Bool :=
  decide (c.gesloten.nr < ingangToegankelijkheid.nr) && !c.gewijzigd &&
    decide (op.nr < (ingangToegankelijkheid.plusJaren 5).nr)

/-- Mag de dienst op een dag onder dit contract worden verleend? Het hoofdstuk geldt vanaf 28 juni 2025. -/
@[artikel "7a.2" 1]
def Communicatiedienst.magOp (c : Communicatiedienst) (contract : Dienstverleningscontract) (op : Datum) : Bool :=
  decide (op.nr < ingangToegankelijkheid.nr) || !c.verboden || contract.loopt op

/-- **Dezelfde dienst mag voor een oude klant wel en voor een nieuwe niet.** Dat verschil duurt tot en met 27 juni 2030. -/
theorem oudContract_uitstel (c : Communicatiedienst) (h : c.verboden = true) :
    c.magOp ⟨⟨2025, 6, 27⟩, false⟩ peildatum = true ∧ c.magOp ⟨⟨2025, 6, 28⟩, false⟩ peildatum = false ∧
    c.magOp ⟨⟨2025, 6, 27⟩, true⟩ peildatum = false ∧
    c.magOp ⟨⟨2025, 6, 27⟩, false⟩ ⟨2030, 6, 27⟩ = true ∧ c.magOp ⟨⟨2025, 6, 27⟩, false⟩ ⟨2030, 6, 28⟩ = false := by
  simp only [Communicatiedienst.magOp, h]
  decide

/-- Art. 7a.3 lid 1 en 2: de Autoriteit Consument en Markt is de bevoegde autoriteit van art. 13 lid 4 en 5 en van art. 23 lid 2 van de
richtlijn. -/
@[artikel "7a.3" 1, artikel "7a.3" 2]
inductive Toezichthouder where
  | autoriteitConsumentEnMarkt | minister | autoriteitPersoonsgegevens
  deriving DecidableEq, Repr

@[artikel "7a.3" 1, artikel "7a.3" 2]
def art7a_3_bevoegd : Toezichthouder := .autoriteitConsumentEnMarkt

/-- Een bepaling, voor zover art. 15.1 het toezicht erop verdeelt. -/
@[artikel "15.1" 1, artikel "15.1" 2, artikel "15.1" 3]
inductive Toezichtonderwerp where
  /-- Lid 1: bijvoorbeeld frequenties, aftappen (hoofdstuk 13) en vertrouwensdiensten. -/
  | lid1
  /-- Lid 2: onder meer art. 11.3a. -/
  | lid2
  /-- Lid 3: "andere bepalingen van deze wet". -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 15.1: wie toezicht houdt. De uitzonderingen in lid 3, zoals art. 5.4, staan hier niet in. -/
@[artikel "15.1" 1, artikel "15.1" 2, artikel "15.1" 3]
def Toezichtonderwerp.toezicht : Toezichtonderwerp → Toezichthouder
  | .lid1 => .minister
  | .lid2 => .autoriteitPersoonsgegevens
  | .overig => .autoriteitConsumentEnMarkt

/-- Hoofdstuk 7a staat niet in art. 15.1 lid 1 en 2 en valt dus onder lid 3. Dat klopt met de aanwijzing in art. 7a.3. -/
theorem art7a_3_past : Toezichtonderwerp.overig.toezicht = art7a_3_bevoegd := rfl

end Wetgeving.Telecommunicatiewet
