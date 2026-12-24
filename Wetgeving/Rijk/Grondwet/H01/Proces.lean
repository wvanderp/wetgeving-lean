import Wetgeving.Rijk.Grondwet.H01.Grondslag
import Basis.Looptijd

/-!
# Grondwet, art. 16–18: strafbaarheid, eerlijk proces en rechtsbijstand

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>
-/

namespace Wetgeving.Grondwet

/-! ## Art. 16: geen straf zonder voorafgaande wet -/

/-- Een strafbepaling met haar grondslag en de tijd waarin zij geldt. -/
@[artikel "16"]
structure Strafbepaling where
  grondslag : Grondslag
  looptijd : Looptijd
  deriving DecidableEq, Repr

/-- Art. 16: "Geen feit is strafbaar dan uit kracht van een daaraan voorafgegane wettelijke strafbepaling."

Interpretatiekeuze: een "wettelijke" strafbepaling is er een bij of krachtens de wet, dus ook in een gemeentelijke
verordening (art. 154 Gemeentewet). De engere lezing zou alleen de formele wet toelaten. Add. art. IX maakt een
uitzondering; zie `Additioneel/AdditioneleArtikelen.lean`. -/
@[artikel "16"]
def art16_strafbaar (feit : Datum) (bepalingen : List Strafbepaling) : Bool :=
  bepalingen.any fun b => bijOfKrachtensDeWet b.grondslag && b.looptijd.geldtOp feit

vereist WetboekVanStrafrecht art "1" lid 1 voor art16_strafbaar omdat "dezelfde regel in het strafrecht"

/-- Een strafbepaling die pas na het feit gaat gelden, maakt het feit niet strafbaar. -/
theorem art16_geenTerugwerkendeKracht (feit : Datum) (bs : List Strafbepaling)
    (h : ∀ b ∈ bs, feit.nr < b.looptijd.van.nr) : art16_strafbaar feit bs = false := by
  simp only [art16_strafbaar, List.any_eq_false, Bool.and_eq_true, not_and]
  intro b hb _
  have := h b hb
  simp [Looptijd.geldtOp, Nat.not_le.2 this]

/-! ## Art. 17: eerlijk proces -/

/-- Waarover een procedure gaat, voor zover art. 17 lid 1 dat onderscheidt. -/
@[artikel "17" 1]
inductive Procesonderwerp where
  | rechtenEnVerplichtingen
  /-- De gegrondheid van een tegen iemand ingestelde vervolging. -/
  | vervolging
  | ander
  deriving DecidableEq, Repr

/-- Een behandeling door de rechter, beoordeeld op de vier eisen van lid 1. Het zijn alle vier open normen. -/
@[artikel "17" 1]
structure Proces where
  onderwerp : Procesonderwerp
  eerlijk : Bool
  binnenRedelijkeTermijn : Bool
  onafhankelijk : Bool
  onpartijdig : Bool
  deriving DecidableEq, Repr

/-- Art. 17 lid 1 (in 2022 toegevoegd): recht op "een eerlijk proces binnen een redelijke termijn voor een onafhankelijke
en onpartijdige rechter". Het lid kent geen beperkingsclausule. -/
@[artikel "17" 1]
def art17_lid1_nageleefd (p : Proces) : Bool :=
  p.onderwerp == .ander || (p.eerlijk && p.binnenRedelijkeTermijn && p.onafhankelijk && p.onpartijdig)

vereist EVRM art "6" voor art17_lid1_nageleefd omdat "dezelfde waarborg, met een deels ander bereik"

/-- Anders dan de tekst van art. 6 EVRM ("burgerlijke rechten en verplichtingen") beperkt lid 1 zich niet tot burgerlijke
rechten. Alle geschillen over iemands rechten en plichten vallen eronder, ook bestuursrechtelijke. -/
theorem art17_lid1_alleRechten (p : Proces) (h : p.onderwerp = .rechtenEnVerplichtingen)
    (hn : art17_lid1_nageleefd p = true) : p.onafhankelijk = true ∧ p.onpartijdig = true := by
  simp_all [art17_lid1_nageleefd]

/-- Art. 17 lid 2: "Niemand kan tegen zijn wil worden afgehouden van de rechter die de wet hem toekent." -/
@[artikel "17" 2]
def art17_lid2_geschonden (afgehouden tegenZijnWil doorDeWetToegekend : Bool) : Bool :=
  afgehouden && tegenZijnWil && doorDeWetToegekend

/-- Wie vrijwillig arbitrage afspreekt, wordt niet tegen zijn wil van de rechter afgehouden. -/
theorem art17_lid2_vrijwillig (a w : Bool) : art17_lid2_geschonden a false w = false := by simp [art17_lid2_geschonden]

/-! ## Art. 18: rechtsbijstand -/

/-- De soorten procedures waarin iemand hulp kan willen. -/
@[artikel "18" 1]
inductive Procedure where
  | bijDeRechter | administratiefBeroep | bezwaar
  deriving DecidableEq, Repr

/-- Art. 18 lid 1: "Ieder kan zich in rechte en in administratief beroep doen bijstaan." Bezwaar bij het orgaan dat zelf
besliste, is geen van beide; de Algemene wet bestuursrecht geeft het recht daar wel. -/
@[artikel "18" 1]
def art18_lid1_bijstand : Procedure → Bool
  | .bijDeRechter | .administratiefBeroep => true
  | .bezwaar => false

vereist AlgemeneWetBestuursrecht art "2:1" voor art18_lid1_bijstand omdat "bijstand in het verkeer met bestuursorganen, ook in bezwaar"

/-- Art. 18 lid 2: regels over rechtsbijstand aan minder draagkrachtigen. -/
@[artikel "18" 2]
def art18_lid2_draagkracht : Opdracht := ⟨.regelen, true⟩

vereist WetOpDeRechtsbijstand voor art18_lid2_draagkracht omdat "gesubsidieerde rechtsbijstand"

end Wetgeving.Grondwet
