import Wetgeving.Gemeente.Nissewaard.AanplakbordenNissewaard.H01.Aanwijzing
import Wetgeving.Gemeente.Nissewaard.AfwijkendeSluitingstijdenNissewaard2020.H01.Aanwijzing
import Wetgeving.Gemeente.Nissewaard.HondenlosloopgebiedenNissewaard.H01.Aanwijzing
import Wetgeving.Gemeente.Nissewaard.CameratoezichtNissewaard.H01.Aanwijzing
import Wetgeving.Gemeente.Nissewaard.CollectieveFestiviteitenNissewaard.H01.Aanwijzing
import Wetgeving.Gemeente.Nissewaard.ParkeerexcessenGroteVoertuigenNissewaard.H01.Aanwijzing
import Wetgeving.Gemeente.Nissewaard.AanwijzingsbesluitStandplaatsenNissewaard.H01.Aanwijzing
import Wetgeving.Gemeente.Nissewaard.ToezichthoudersNissewaard.H01.Aanwijzing

/-!
# Algemene plaatselijke verordening Nissewaard 2016 (CVDR445575/3): overgang

De oude APV die APV 6:4 intrekt. Dit bestand legt vast op welke oude bepaling elk lokaal besluit
berustte en welke bepaling van de APV 2020 (CVDR639813/8) daarmee overeenkomt. Daarmee is APV
6:5 lid 1 per besluit te toetsen.
-/

namespace Wetgeving.APVNissewaard2016

/-- Versie 3 gold van 9 februari 2019 tot en met 28 april 2020. -/
def versie3_looptijd : Looptijd := ⟨⟨2019, 2, 9⟩, some ⟨2020, 4, 28⟩⟩

/-- De APV 2020 is op 28 april 2020 bekendgemaakt en trad de volgende dag in werking. -/
def inwerkingtredingApv2020 : Datum := ⟨2020, 4, 29⟩

/-- Een APV-bepaling: hoofdstuk, nummer, eventuele letter en lid (`none`: het hele artikel). -/
structure Bepaling where
  hoofdstuk : Nat
  nummer : Nat
  letter : String := ""
  lid : Option Nat := none
  deriving DecidableEq, Repr

/-- De lokale besluiten uit de tijd van de oude APV. Een besluit met twee grondslagen (honden,
aanplakborden, parkeren) staat er per onderdeel in. -/
inductive OudBesluit where
  | aanplakbordenAanwijzing
  | aanplakbordenRegels
  | sluitingstijden2020
  | hondenlosloop
  | hondenuitlaat
  | cameratoezicht
  | festiviteiten2020
  | parkerenGroteVoertuigen
  | slapenInVrachtauto
  | standplaatsen
  | toezichthoudersStaatsbosbeheer
  deriving DecidableEq, Repr

def OudBesluit.alle : List OudBesluit :=
  [.aanplakbordenAanwijzing, .aanplakbordenRegels, .sluitingstijden2020, .hondenlosloop,
    .hondenuitlaat, .cameratoezicht, .festiviteiten2020, .parkerenGroteVoertuigen,
    .slapenInVrachtauto, .standplaatsen, .toezichthoudersStaatsbosbeheer]

/-- De bepaling van de APV 2016 die de bevoegdheid gaf. -/
def OudBesluit.oud : OudBesluit → Bepaling
  | .aanplakbordenAanwijzing => ⟨2, 42, "", some 4⟩
  | .aanplakbordenRegels => ⟨2, 42, "", some 6⟩
  | .sluitingstijden2020 => ⟨2, 30, "", some 1⟩
  | .hondenlosloop => ⟨2, 57, "", some 2⟩
  | .hondenuitlaat => ⟨2, 58, "", some 3⟩
  | .cameratoezicht => ⟨2, 77, "", some 1⟩
  | .festiviteiten2020 => ⟨4, 2, "", some 1⟩
  | .parkerenGroteVoertuigen => ⟨5, 8, "", some 2⟩
  | .slapenInVrachtauto => ⟨5, 8, "a", none⟩
  | .standplaatsen => ⟨5, 17, "", some 4⟩
  | .toezichthoudersStaatsbosbeheer => ⟨6, 2, "", some 2⟩

/-- De overeenkomstige bepaling in de APV 2020, versie 8. -/
def OudBesluit.nieuw : OudBesluit → Bepaling
  | .aanplakbordenAanwijzing => ⟨2, 42, "", some 5⟩
  | .aanplakbordenRegels => ⟨2, 42, "", some 7⟩
  | .standplaatsen => ⟨5, 18, "", some 5⟩
  | b => b.oud

/-- De grondslag die APV 6:5 leden 2–9 noemt; `none` als het besluit daar niet staat. -/
def OudBesluit.volgensArt6_5 : OudBesluit → Option Bepaling
  | .aanplakbordenAanwijzing => some ⟨2, 42, "", some 5⟩
  | .aanplakbordenRegels => some ⟨2, 42, "", some 7⟩
  | .sluitingstijden2020 => some ⟨2, 30, "", none⟩
  | .hondenlosloop => some ⟨2, 57, "", some 2⟩
  | .hondenuitlaat => some ⟨2, 58, "", some 3⟩
  | .cameratoezicht => some ⟨2, 77, "", some 1⟩
  | .festiviteiten2020 => some ⟨4, 2, "", some 1⟩
  | .parkerenGroteVoertuigen => some ⟨5, 8, "", some 2⟩
  | .slapenInVrachtauto => none
  | .standplaatsen => some ⟨5, 18, "", some 2⟩
  | .toezichthoudersStaatsbosbeheer => none

/-- Wanneer het besluit gold, uit de module van dat besluit. -/
def OudBesluit.looptijd : OudBesluit → Looptijd
  | .aanplakbordenAanwijzing | .aanplakbordenRegels => AanplakbordenNissewaard.art5_looptijd
  | .sluitingstijden2020 => AfwijkendeSluitingstijdenNissewaard2020.art2_looptijd2020
  | .hondenlosloop | .hondenuitlaat => HondenlosloopgebiedenNissewaard.art3_looptijd
  | .cameratoezicht =>
      ⟨CameratoezichtNissewaard.art1_versie1.looptijd.van, some CameratoezichtNissewaard.art2_laatsteDag⟩
  | .festiviteiten2020 => CollectieveFestiviteitenNissewaard.art1_besluit2020.looptijd
  | .parkerenGroteVoertuigen | .slapenInVrachtauto =>
      ParkeerexcessenGroteVoertuigenNissewaard.art6_looptijd
  | .standplaatsen => AanwijzingsbesluitStandplaatsenNissewaard.art9_looptijd
  | .toezichthoudersStaatsbosbeheer =>
      ToezichthoudersNissewaard.Groep.looptijd .boaStaatsbosbeheer

/-- APV 6:5 lid 1: gold het besluit toen de APV 2020 in werking trad? De overeenkomstige bepaling
bestaat voor elk besluit (`OudBesluit.nieuw`). Koppelpunt voor `Art6_5_OudBesluit`. -/
def geldtAlsNieuw (b : OudBesluit) : Bool := b.looptijd.geldtOp inwerkingtredingApv2020

/-- Alle elf besluiten zijn overgegaan. -/
theorem allesOvergegaan (b : OudBesluit) : geldtAlsNieuw b = true := by cases b <;> decide

/-- Op de peildatum gelden er vier niet meer: de twee besluiten voor 2020, het cameratoezicht tot en met 2025 en
het standplaatsenbesluit. -/
theorem nietMeerOpPeildatum :
    OudBesluit.alle.filter (fun b => !b.looptijd.geldtOp peildatum) =
      [.sluitingstijden2020, .cameratoezicht, .festiviteiten2020, .standplaatsen] := by decide

/-- **Bevinding**: alleen bij het standplaatsenbesluit noemt APV 6:5 een ander lid dan het lid dat
met de oude grondslag overeenkomt: 5:18 lid 2 (het aanvraagformulier) in plaats van lid 5. -/
theorem art6_5_foutieveGrondslag :
    OudBesluit.alle.filter (fun b => b.volgensArt6_5.any (fun v => v.lid.isSome && v != b.nieuw)) =
      [.standplaatsen] := by decide

/-- Twee onderdelen staan niet in APV 6:5 leden 2–9 en gelden alleen via lid 1. -/
theorem alleenViaLid1 : OudBesluit.alle.filter (·.volgensArt6_5.isNone) =
    [.slapenInVrachtauto, .toezichthoudersStaatsbosbeheer] := by decide

/-- De oude en de nieuwe APV sluiten op elkaar aan. -/
example : versie3_looptijd.geldtOp ⟨2020, 4, 28⟩ = true ∧
    versie3_looptijd.geldtOp inwerkingtredingApv2020 = false ∧
    Datum.nr ⟨2020, 4, 28⟩ + 1 = inwerkingtredingApv2020.nr := by decide

end Wetgeving.APVNissewaard2016
