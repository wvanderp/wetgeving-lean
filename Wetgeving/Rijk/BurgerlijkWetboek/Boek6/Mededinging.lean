import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 6, art. 6:193k: begrippen bij schade door een inbreuk op het mededingingsrecht

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De norm die een onderneming heeft geschonden. -/
@[artikel "6:193k"]
inductive GeschondenNorm where
  /-- Kartelverbod of misbruik van een machtspositie (art. 101 en 102 VWEU). -/
  | vweu101 | vweu102
  /-- Mededingingsrecht van een lidstaat. `parallel`: toegepast naast art. 101 of 102 VWEU (Verordening 1/2003, art. 3 lid 1). -/
  | lidstaat (parallel : Bool)
  /-- Art. 6 en 24 Mededingingswet: hetzelfde voor Nederland. -/
  | mededingingswet6 | mededingingswet24
  /-- Een andere norm, bijvoorbeeld het toezicht op fusies of een regel voor eerlijke reclame. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 6:193k onder a: een "inbreuk op het mededingingsrecht". -/
@[artikel "6:193k"]
def GeschondenNorm.inbreuk : GeschondenNorm → Bool
  | .lidstaat p => p
  | .ander => false
  | _ => true

/-- **Buitenlands kartelrecht telt alleen naast het Europese.** Een louter nationale regel van een ander land geeft geen "inbreuk op het mededingingsrecht". -/
theorem art6_193k_lidstaat (p : Bool) : (GeschondenNorm.lidstaat p).inbreuk = p ∧ GeschondenNorm.vweu102.inbreuk = true ∧ GeschondenNorm.mededingingswet24.inbreuk = true := ⟨rfl, rfl, rfl⟩

/-- Wie een norm schond (art. 6:193k onder b). -/
@[artikel "6:193k"]
inductive Normschender where
  | onderneming | ondernemersvereniging
  /-- Bijvoorbeeld een bestuurder of een andere natuurlijke persoon die zelf geen onderneming drijft. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 6:193k onder b: een "inbreukpleger": "een onderneming of ondernemersvereniging die een inbreuk op het mededingingsrecht heeft gepleegd". -/
@[artikel "6:193k"]
def Normschender.inbreukpleger (w : Normschender) (geschonden : GeschondenNorm) : Bool := w != .ander && geschonden.inbreuk

/-- **Ook de branchevereniging kan inbreukpleger zijn, haar directeur als persoon niet.** Wie een andere norm schendt, is het nooit. -/
theorem art6_193k_inbreukpleger (n : GeschondenNorm) (w : Normschender) : Normschender.ondernemersvereniging.inbreukpleger n = n.inbreuk ∧ Normschender.onderneming.inbreukpleger n = n.inbreuk ∧ Normschender.ander.inbreukpleger n = false ∧ w.inbreukpleger .ander = false := by
  cases w <;> simp [Normschender.inbreukpleger, GeschondenNorm.inbreuk]

/-- Een instantie die het mededingingsrecht toepast (art. 6:193k onder c). -/
@[artikel "6:193k"]
inductive Mededingingstoezichthouder where
  | europeseCommissie
  /-- Door een lidstaat aangewezen volgens art. 35 van Verordening (EG) nr. 1/2003 en bevoegd art. 101 en 102 VWEU toe te passen. -/
  | aangewezenDoorLidstaat
  /-- De Autoriteit Consument en Markt, voor zover zij niet als aangewezen autoriteit optreedt. -/
  | acm
  | ander
  deriving DecidableEq, Repr

/-- Art. 6:193k onder c: treedt deze instantie bij het toepassen van deze norm op als "mededingingsautoriteit"? De ACM "voor zover het de toepassing van artikel 6 of 24 van de Mededingingswet betreft". -/
@[artikel "6:193k"]
def Mededingingstoezichthouder.mededingingsautoriteit (t : Mededingingstoezichthouder) (toegepast : GeschondenNorm) : Bool := match t with
  | .europeseCommissie | .aangewezenDoorLidstaat => true
  | .acm => toegepast == .mededingingswet6 || toegepast == .mededingingswet24
  | .ander => false

/-- **De ACM is mededingingsautoriteit bij het kartelverbod en bij misbruik van een machtspositie, niet bij haar andere taken**, zoals het toezicht op reclame. -/
theorem art6_193k_autoriteit (n : GeschondenNorm) : [GeschondenNorm.mededingingswet6, .mededingingswet24, .ander].map Mededingingstoezichthouder.acm.mededingingsautoriteit = [true, true, false] ∧
    Mededingingstoezichthouder.europeseCommissie.mededingingsautoriteit n = true ∧ Mededingingstoezichthouder.aangewezenDoorLidstaat.mededingingsautoriteit n = true ∧ Mededingingstoezichthouder.ander.mededingingsautoriteit n = false := ⟨by decide, rfl, rfl, rfl⟩

/-- Art. 6:193k onder g: meerkosten: "het verschil tussen de daadwerkelijk betaalde prijs en de prijs die zonder de inbreuk … van toepassing was geweest". -/
@[artikel "6:193k"]
def art6_193k_meerkosten (betaald zonderInbreuk : Nat) : Nat := betaald - zonderInbreuk

/-- Van wie iemand kocht (art. 6:193k onder h en i). -/
@[artikel "6:193k"]
inductive Afnemer where
  /-- h: rechtstreeks van de inbreukpleger. -/
  | direct
  /-- i: van een directe of een volgende afnemer, ook als het product is verwerkt in iets anders. -/
  | indirect
  deriving DecidableEq, Repr

/-- Art. 6:193k onder h en i: de soort afnemer, naar het aantal tussenhandelaren na de inbreukpleger. -/
@[artikel "6:193k"]
def art6_193k_afnemer : Nat → Afnemer
  | 0 => .direct
  | _ + 1 => .indirect

/-- **Wie bier van een brouwerskartel in de supermarkt koopt, is indirecte afnemer; de supermarkt is directe afnemer.** Berekent zij de opslag helemaal door, dan
draagt zij zelf geen meerkosten: haar inkoopverschil is gelijk aan wat de klant meer betaalt. -/
theorem art6_193k_doorberekend (inkoop opslag marge : Nat) : art6_193k_afnemer 0 = .direct ∧ art6_193k_afnemer 1 = .indirect ∧
    art6_193k_meerkosten (inkoop + opslag) inkoop = art6_193k_meerkosten (inkoop + opslag + marge) (inkoop + marge) := by
  refine ⟨rfl, rfl, ?_⟩; unfold art6_193k_meerkosten; omega

end Wetgeving.BurgerlijkWetboek
