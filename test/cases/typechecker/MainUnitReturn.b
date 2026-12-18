module MainUnitReturn
interface {
    // main cannot return any value, not even {}.
    function main(): {}
    {
        return {};
    }
}
