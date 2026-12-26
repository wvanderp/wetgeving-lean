import Basis.Verwijzing

/-!
# Verordening Europees Openbaar Ministerie, art. 4, 22 en 25: voor welke strafbare feiten

Bron: geconsolideerde tekst van 10 januari 2021 (CELEX 02017R1939-20210110).
<https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02017R1939-20210110>

Het Europees Openbaar Ministerie (EOM) vervolgt fraude met geld van de Europese Unie. Deze artikelen luiden nog als in 2017.
-/

namespace Wetgeving.VerordeningEOM

/-- Het soort strafbaar feit. -/
@[artikel "22" 1, artikel "22" 2, artikel "22" 3, artikel "22" 4]
inductive Feitsoort where
  /-- Lid 1: schaadt de financiële belangen van de Unie (Richtlijn (EU) 2017/1371), niet over btw. -/
  | financieleBelangen
  /-- Lid 1, tweede zin: btw-fraude (art. 3 lid 2 onder d van die richtlijn), met het aantal lidstaten waarop zij betrekking heeft. -/
  | btwFraude (lidstaten : Nat)
  /-- Lid 2: deelneming aan een criminele organisatie; `gericht`: haar activiteit omvat een feit van lid 1. -/
  | crimineleOrganisatie (gericht : Bool)
  /-- Lid 3: onlosmakelijk verbonden met een feit van lid 1. -/
  | onlosmakelijkVerbonden
  /-- Lid 4: nationale directe belastingen, met wat daarmee onlosmakelijk is verbonden. -/
  | directeBelastingen
  | ander
  deriving DecidableEq, Repr

/-- Een strafbaar feit. -/
@[artikel "22" 1, artikel "25" 2]
structure Feit where
  soort : Feitsoort
  /-- De werkelijke of dreigende schade voor de Unie, in euro. -/
  schade : Nat
  /-- Art. 25 lid 2 onder a: gevolgen op het niveau van de Unie die een onderzoek vereisen (open norm). -/
  gevolgenVoorUnie : Bool := false
  /-- Art. 25 lid 2 onder b: een ambtenaar of lid van een instelling van de Unie kan worden verdacht. -/
  verdachteVanUnie : Bool := false
  deriving DecidableEq, Repr

/-- Art. 22: het EOM is bevoegd. Btw-fraude telt alleen bij twee of meer lidstaten en ten minste € 10.000.000 schade. -/
@[artikel "22" 1, artikel "22" 2, artikel "22" 3, artikel "22" 4]
def Feit.bevoegd (f : Feit) : Bool :=
  match f.soort with
  | .financieleBelangen | .onlosmakelijkVerbonden => true
  | .btwFraude lidstaten => decide (2 ≤ lidstaten) && decide (10000000 ≤ f.schade)
  | .crimineleOrganisatie gericht => gericht
  | .directeBelastingen | .ander => false

/-- Art. 25 lid 2: bij minder dan € 10.000 schade treedt het EOM alleen op in de gevallen a en b. -/
@[artikel "25" 2]
def Feit.magOptreden (f : Feit) : Bool := decide (10000 ≤ f.schade) || f.gevolgenVoorUnie || f.verdachteVanUnie

/-- Art. 4: het feit hoort bij de taken van het EOM: het is bevoegd en mag optreden. De verdeling met de nationale autoriteiten van art. 25
lid 3 en 4 en de plaats van het feit (art. 23) staan hier niet in. -/
@[artikel "4"]
def Feit.taakEOM (f : Feit) : Bool := f.bevoegd && f.magOptreden

/-- **Grote btw-fraude in één land blijft een nationale zaak**, hoe hoog de schade ook is. Over de grens begint het EOM bij tien miljoen. -/
theorem btwFraude_grens (schade : Nat) (a b : Bool) :
    (Feit.mk (.btwFraude 1) schade a b).taakEOM = false ∧ (Feit.mk (.btwFraude 2) 9999999 a b).taakEOM = false ∧
    (Feit.mk (.btwFraude 2) 10000000 a b).taakEOM = true := by
  refine ⟨?_, ?_, ?_⟩ <;> cases a <;> cases b <;> simp [Feit.taakEOM, Feit.bevoegd, Feit.magOptreden]

/-- **Een kleine fraude met Europese subsidie is alleen voor het EOM als er een ambtenaar van de Unie bij betrokken is of de gevolgen
verder reiken.** Vanaf € 10.000 maakt dat niet uit. -/
theorem subsidiefraude_klein (a b : Bool) :
    (Feit.mk .financieleBelangen 9999 a b).taakEOM = (a || b) ∧ (Feit.mk .financieleBelangen 10000 a b).taakEOM = true := by
  cases a <;> cases b <;> decide

/-- Voor inkomsten- of winstbelasting is het EOM "in geen geval" bevoegd, ook niet als het feit met Uniefraude samenhangt. -/
theorem directeBelastingen_nooit (schade : Nat) (a b : Bool) : (Feit.mk .directeBelastingen schade a b).taakEOM = false := rfl

end Wetgeving.VerordeningEOM
